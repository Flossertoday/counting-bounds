"""Replay selected local modules, tracking hashes of the actual checked inputs."""
from __future__ import annotations

from graphlib import TopologicalSorter
import hashlib
import re
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DRAFT = ROOT / "drafts"
DRAFT.mkdir(exist_ok=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(*args, log=None, env=None, cwd=ROOT):
    p = subprocess.run(args, cwd=cwd, env=env, text=True, encoding="utf-8",
                       errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if log is not None:
        (DRAFT / log).write_text(p.stdout, encoding="utf8")
    if p.returncode != 0:
        raise SystemExit(f"{args!r} returned {p.returncode}\n{p.stdout[-4000:]}")
    return p.stdout


def modules():
    return {".".join(p.relative_to(ROOT).with_suffix("").parts): p
            for p in sorted((ROOT / "CountingBounds").rglob("*.lean"))}


PARTS = (".olean", ".olean.server", ".olean.private")


def hashes(mod, path):
    obj = ROOT / ".lake/build/lib/lean" / Path(*mod.split("."))
    return {"source": digest(path),
            "objects": [digest(obj.with_suffix(ext)) for ext in PARTS]}


def ordered(local):
    graph = TopologicalSorter()
    for mod, path in local.items():
        deps = re.findall(r"^(?:public )?import (CountingBounds\.[\w.]+)",
                          path.read_text(encoding="utf-8-sig"), re.M)
        graph.add(mod, *deps)
    seq = list(graph.static_order())
    if set(seq) != local.keys():
        raise ValueError(f"Missing dependencies: {set(seq)-local.keys()}")
    return seq


def parse_log(output, seq):
    """Only accept an exact list in the planned order, without repeats or warnings."""
    blocks = {}
    helpers = []
    for line in output.splitlines():
        if line.startswith("compiler helper ") and line.endswith("._unsafe_rec"):
            helpers.append(line)
            continue
        if not line.startswith("replaying "):
            raise ValueError(f"bad replay message: {line}")
        name = line.removeprefix("replaying ")
        if name in blocks:
            raise ValueError(f"duplicate replay: {name}")
        blocks[name] = "\n".join(helpers+[line])
        helpers = []
    if helpers or list(blocks) != seq:
        raise ValueError("wrong replay batch order or coverage")
    return blocks


def replay(env=None):
    """Start with external dependencies only. Each iteration extends the
    environment produced by the previous kernel check, with no re-import
    of a local object as an already trusted theorem."""
    env = env or os.environ.copy()
    out = DRAFT / "replay"
    out.mkdir(exist_ok=True)
    local = modules()
    seq = ordered(local)
    (DRAFT / "modules").write_text("\n".join(seq)+"\n", encoding="utf8", newline="\n")
    before = {m: hashes(m, p) for m, p in local.items()}
    print("Replaying project objects in the Lean kernel", flush=True)
    output = run("lean", "-DwarningAsError=true", "--run", "scripts/Replay.lean",
                 "drafts/modules", log="kernel-replay.log", env=env)
    blocks = parse_log(output, seq)
    for mod in seq:
        if before[mod] != hashes(mod, local[mod]):
            raise ValueError(f"inputs changed during replay of {mod}")
        (out / (mod+".log")).write_text(blocks[mod]+"\n", encoding="utf8", newline="\n")
        (out / (mod+".json")).write_text(
            json.dumps({**before[mod], "result": blocks[mod]}, ensure_ascii=False), encoding="utf8")


def individually(names):
    """Optional, slower per-module diagnostics using the stock LeanChecker."""
    for mod in modules():
        if not any(mod.startswith(prefix) for prefix in names):
            continue
        print(f"checking {mod}", flush=True)
        result = run("leanchecker", "--verbose", mod, log=f"diagnostic-{mod}.log")
        if f"replaying {mod}" not in result.splitlines():
            raise SystemExit(f"checker did not identify {mod}: {result!r}")


if __name__ == "__main__":
    individually(sys.argv[1:]) if sys.argv[1:] else replay()
