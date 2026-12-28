"""Check the five-page analytic note and replay its Lean proofs."""
from __future__ import annotations

import argparse
import json
import os
import re

from kernel import ALLOWED, evidence, guard, require
from replay import DRAFT, ROOT, digest, modules, run

BASE = "CountingBounds.Paper."
ENDPOINTS = {BASE + n for n in """
window_bounds finite_horizon gaussian long_run uniform_rate ratio_maximum ratio_eq_b_iff
one_lt_b gaussian_projection gaussian_H gaussian_peak probability_bounds conditional_bounds
conditional_prior raw_silence per_record raw_normalized total_losses
""".split()}
GUIDE = ENDPOINTS | {"CountingBounds.Compensation.count"} | {BASE + n for n in """
prefix_counted raw_observe cheap_tanh critical_tests raw_tests mesh_ground Test.mesh_step
mesh_chain mesh_limit convolution_row_le_of_zero poly_click_le Paired.click projection_loss
single_scale H_sq diagonal_exists Diagonal.unique antitone_ledger reference_last tally_sum
window_sum all_priors observed_prior area_mom prior_finite
""".split()}
STATEMENTS = {"Paper." + n for n in """
window_bounds gaussian_start long_run uniform_rate best_parameter gaussian_posterior posterior centered_click
""".split()}


def release_files():
    fixed = set("""
.gitattributes .gitignore LICENSE CITATION.bib lean-toolchain lake-manifest.json
lakefile.toml CountingBounds.lean Check.lean README.md VERIFICATION.md PROOF_MAP.md
paper/main.tex paper/proof.tex paper/common-zero.pdf paper/common-zero-zh.pdf
scripts/kernel.py scripts/replay.py scripts/Replay.lean scripts/Inventory.lean scripts/verify.py
""".split())
    for folder in ("sections", "english"):
        fixed.update(f"paper/{folder}/{section}.tex" for section in
                     ("01-model", "02-records", "03-gaussian", "04-copies", "05-bound"))
    return fixed | {p.relative_to(ROOT).as_posix() for p in modules().values()}


def integrity():
    paths = release_files()
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        digest_expected, name = line.split("  ", 1)
        require(name in paths and name not in seen, f"Unexpected release file {name}")
        path = ROOT / name
        require(path.resolve() == path and path.is_file() and digest(path) == digest_expected,
                f"Changed release file {name}")
        seen.add(name)
    require(paths == seen, f"Missing checksums for {paths - seen}")
    print(f"Checked {len(paths)} files against SHA256SUMS.", flush=True)


def guard_statements():
    source = (ROOT / "Check.lean").read_text(encoding="utf8")
    require(source.startswith("import CountingBounds\n"), "Check the statement import")
    require(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|run_tac|"
                          r"trustCompiler|extern|partial|implemented_by|ofReduceBool)\b", source),
            "Review the independent statements")
    expected = ENDPOINTS | STATEMENTS
    prints = re.findall(r"^#print axioms (\S+)$", source, re.M)
    require(set(prints) == expected and len(prints) == len(expected), "Changed axiom checks")


def check_statements():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"
    output = run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false",
                 "Check.lean", env=env, log="statements.log")
    printed = re.findall(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                         r"does not depend on any axioms)\s*$", output, re.M)
    expected = ENDPOINTS | STATEMENTS
    require({n for n, _ in printed} == expected and len(printed) == len(expected),
            f"Unexpected statement output: {output[-1200:]}")
    for name, axioms in printed:
        require({x.strip() for x in axioms.split(",") if x.strip()} <= ALLOWED,
                f"Axioms of {name}")
    print(f"Checked {len(ENDPOINTS)} endpoints and {len(STATEMENTS)} independent theorems.",
          flush=True)


def closure(rows, names):
    pending, visited = list(names), set()
    while pending:
        name = pending.pop()
        if name not in rows or name in visited:
            continue
        visited.add(name)
        row = rows[name]
        pending.extend(row["typeRefs"])
        pending.extend(row["termRefs"])
    return visited


def check_guide():
    with (DRAFT / "inventory.jsonl").open(encoding="utf8") as file:
        rows = {x["name"]: x for x in map(json.loads, file)}
    for name in ENDPOINTS:
        row = rows[name]
        require(row["kind"] == "theorem" and row["hasBody"] and not row["private"],
                f"Missing theorem {name}")
    reached = closure(rows, ENDPOINTS)
    forbidden = ("CountingBounds.TwoCopy.", "CountingBounds.Clock.Blocks",
                 "CountingBounds.Arrival.four_thirds", "CountingBounds.Rescale.finite_horizon",
                 "CountingBounds.Trim.lift_bound")
    require(not any(n.startswith(forbidden) for n in rows), "Unexpected proof route")

    def require_steps(endpoint, steps):
        route = closure(rows, [BASE + endpoint])
        missing = {BASE + step for step in steps} - route
        require(not missing, f"Review {endpoint} dependencies on {missing}")

    for endpoint in ("window_bounds", "gaussian", "long_run", "uniform_rate"):
        require_steps(endpoint, ("raw_observe", "raw_normalized", "raw_tests", "projection_loss",
                                 "raw_silence", "mesh_limit", "per_record", "total_losses",
                                 "window_sum", "ratio_sq_gap"))
    for endpoint in ("conditional_bounds", "conditional_prior"):
        require_steps(endpoint, ("observed_prior", "raw_tests", "projection_loss",
                                 "diagonal_exists", "Diagonal.unique", "H_sq", "posterior_bounds"))
    require_steps("conditional_prior", ("area_mom", "prior_finite", "mixed_tests"))
    guide = (ROOT / "PROOF_MAP.md").read_text(encoding="utf8")
    links = re.findall(r"\[\x60([\w.]+)\x60\]\((CountingBounds/[\w/]+\.lean)#L(\d+)\)", guide)
    cited = set()
    for label, path, line in links:
        name = "CountingBounds." + label
        require(name in reached, f"No proof path to {label}")
        row = rows[name]
        require(path == row["module"].replace(".", "/") + ".lean" and int(line) == row["line"],
                f"Update source link for {label}")
        cited.add(name)
    require(GUIDE == cited and len(cited) == len(links),
            f"Check for missing, unexpected or duplicate proof links {GUIDE ^ cited}")
    print(f"Located {len(cited)} proof references in the kernel dependencies.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="Check files without Lean.")
    mode.add_argument("--fresh", action="store_true",
                      help="Require a new project build. No files will be deleted.")
    args = parser.parse_args()
    integrity()
    guard()
    guard_statements()
    if args.sources_only:
        print("Source checks complete. Lean was not run.")
        return
    if args.fresh:
        require(not (ROOT / ".lake/build").exists(), "Use a new checkout for --fresh.")
    before = digest(ROOT / "SHA256SUMS")
    os.environ["PYTHONIOENCODING"] = "utf-8"
    evidence()
    check_statements()
    check_guide()
    require(before == digest(ROOT / "SHA256SUMS"), "The release manifest changed during verification")
    integrity()
    print("The analytic lower bound, posterior inequalities and kernel replay passed.")


if __name__ == "__main__":
    main()
