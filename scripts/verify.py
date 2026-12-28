"""Verify the released source, arithmetic, library and independent statements."""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys

import release

import certificate
from kernel import ALLOWED, evidence, guard, require
from replay import DRAFT, ROOT, digest, modules, run

LIBRARY = {"CountingBounds.Arrival.four_thirds", "CountingBounds.Rescale.finite_horizon"}
CHECKS = LIBRARY | {"Paper.four_thirds", "Paper.finite_horizon"}


def integrity():
    paths = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        value, name = line.split("  ", 1)
        file = ROOT / name
        require(re.fullmatch(r"[a-f0-9]{64}", value) and name not in paths
                and file.resolve().is_relative_to(ROOT) and file.is_file()
                and not file.is_symlink() and digest(file) == value,
                f"Check the release file {name}")
        paths.add(name)
    sources = {p.relative_to(ROOT).as_posix() for p in modules().values()}
    require(sources == {p for p in paths if p.startswith("CountingBounds/")},
            "Library file set differs from the manifest")
    required = {"LICENSE", "CITATION.bib", "lean-toolchain", "lake-manifest.json", "lakefile.toml", "CountingBounds.lean",
                ".gitattributes", ".gitignore", "README.md", "VERIFICATION.md", "PROOF_MAP.md",
                "PRIOR_ART.md", "Check.lean", "paper/main.tex", "paper/comparison.tex",
                "paper/proof.tex", "paper/counting-bounds.pdf",
                "scripts/kernel.py", "scripts/replay.py", "scripts/Inventory.lean",
                "scripts/Replay.lean", "scripts/certificate.py", "scripts/verify.py"}
    required.update({"scripts/release.py", "FOUR_THIRDS.md", "common-zero/SHA256SUMS"})
    required.update("common-zero/" + s for s in release.sources())
    subprocess.run([sys.executable, "-B", "scripts/verify.py", "--sources-only"],
                   cwd=release.NOTE, check=True)
    if (ROOT / "docs").exists():
        release.verify_downloads()
        names = {".nojekyll", "index.html", "summary.md", "experiment.svg", "bound.js",
                 "mark.svg", "paper.css", "CITATION.bib", "LICENSE.txt", "Check.lean",
                 "counting-bounds.pdf", "counting-bounds-lean.zip", "four-thirds.html",
                 "note.css", "common-zero.js", "common-zero.md", release.BUNDLE, *release.COPIES}
        required.update("docs/" + name for name in names)
        for page, source in [("counting-bounds.pdf", "paper/counting-bounds.pdf"),
                             ("CITATION.bib", "CITATION.bib"), ("LICENSE.txt", "LICENSE"),
                             ("Check.lean", "Check.lean")]:
            require(digest(ROOT / "docs" / page) == digest(ROOT / source),
                    f"Outdated website copy of {source}")
    require(required | sources == paths, "Review missing or unexpected manifest entries")
    print(f"Verified {len(paths)} file hashes.", flush=True)


def check_statements():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    text = run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
               "Check.lean", env=env, log="statements.log")
    printed = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^]]*)\]", text, re.M)
    require(len(printed) == len(CHECKS) and {n for n, _ in printed} == CHECKS,
            f"Unexpected statement output: {text[-1200:]}")
    for name, axioms in printed:
        require({x.strip() for x in axioms.split(",")} <= ALLOWED, f"Axioms of {name}")
    print(text.strip(), flush=True)


def check_guide():
    """Check that all named steps in the note are used in the two proofs."""
    with (DRAFT / "inventory.jsonl").open(encoding="utf8") as file:
        declarations = {x["name"]: x for x in map(json.loads, file)}
    pending = list(LIBRARY)
    visited = set()
    while pending:
        name = pending.pop()
        if name not in declarations or name in visited:
            continue
        visited.add(name)
        row = declarations[name]
        pending.extend(row["typeRefs"])
        pending.extend(row["termRefs"])
    tex = (ROOT / "paper/proof.tex").read_text(encoding="utf-8")
    cited = {"CountingBounds." + s.replace(r"\_", "_")
             for s in re.findall(r"\\lean\{([^}]+)\}", tex)}
    require(LIBRARY <= cited and cited <= visited, f"Review proof references: {cited - visited}")
    guide = (ROOT / "PROOF_MAP.md").read_text(encoding="utf-8")
    for name in sorted(cited):
        row = declarations[name]
        path = row["module"].replace(".", "/") + ".lean"
        label = name.removeprefix("CountingBounds.")
        require(f"[`{label}`]({path}#L{row['line']})" in guide,
                f"Update the source link for {label}")
    print(f"Located {len(cited)} guide references in the proofs and in the source map.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--sources-only", action="store_true",
                         help="Check hashes and arithmetic without running Lean.")
    options.add_argument("--development", action="store_true",
                         help="Run the full proof checks without comparing the release hashes.")
    parser.add_argument("--fresh", action="store_true",
                        help="Require a new project build. No files will be deleted.")
    parser.add_argument("--both", action="store_true",
                        help="Also build and replay the separate analytic proof in common-zero/.")
    args = parser.parse_args()
    if args.sources_only and args.fresh:
        parser.error("--fresh requires a Lean build")
    if not args.development:
        integrity()
    certificate.verify()
    guard()
    if args.sources_only:
        print("Source checks complete. Lean was not run.")
        return
    if args.fresh:
        require(not (ROOT / ".lake/build").exists(), "Use a fresh unpacked copy for --fresh.")
    before = digest(ROOT / "Check.lean")
    os.environ["PYTHONIOENCODING"] = "utf-8"
    evidence()
    check_statements()
    check_guide()
    require(before == digest(ROOT / "Check.lean"), "Check.lean changed during verification")
    if not args.development:
        integrity()
    print("Both statements and the kernel replay passed.", flush=True)
    if args.both:
        subprocess.run([sys.executable, "-B", "scripts/verify.py",
                        *(["--fresh"] if args.fresh else [])], cwd=release.NOTE, check=True)


if __name__ == "__main__":
    main()
