# Verifying the 4/3 proof and the two releases

This page covers the original nine-page note. For the analytic proof alone, follow the [five-page verification guide](common-zero/VERIFICATION.md). To check both projects, first run `lake exe cache get` in each project and then `python scripts/verify.py --both` from the root. The two libraries have separate build directories.

Use the repository root as the working directory for the 4/3 proof. The [toolchain](lean-toolchain) selects Lean 4.36.0. The [lock file](lake-manifest.json) pins Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the other dependencies. Keep this file unchanged.

## Choose a check

**Quick check** with only the Python 3.11+ standard library

```sh
python scripts/verify.py --sources-only
```

This checks both releases' [file hashes](SHA256SUMS) and the contents of the new [analytic proof archive](docs/common-zero-lean.zip), compares the table in [the note](paper/proof.tex) with [the Lean data](CountingBounds/Certificate/Weights.lean) and repeats the arithmetic using fractions. It checks 88 finite cases, 11 polynomial tails and the initial allowance. It also screens the library source for forbidden proof shortcuts. This command skips the stochastic proof. A checksum helps detect a changed copy. Authenticating the source also requires a trusted copy of the manifest or a trusted revision.

**Full check** with Git, [Elan](https://github.com/leanprover/elan) and Python 3.11+

```sh
lake exe cache get
python scripts/verify.py
```

The first command downloads dependencies and cached Mathlib objects. Allow several gigabytes of storage. On Windows a short checkout path helps with deep dependency trees. The second command runs these steps.

1. Run the quick check. Build the [library](CountingBounds.lean) with `autoImplicit = false` and warnings treated as errors. Check Lean's version, the package revisions and tracked dependency edits.
2. [Inventory](scripts/Inventory.lean) the project declarations, their types, bodies and axiom dependencies. Check that every theorem has a proof term. Compare Lean's axiom collection with `#print axioms` for public theorem declarations with source positions. The permitted set is `propext`, `Classical.choice` and `Quot.sound`.
3. [Replay](scripts/Replay.lean) the 24 library modules in dependency order starting with external imports only. Compare the rechecked constants with the loaded declarations. The import-only entry file is checked separately.
4. Compile [Check.lean](Check.lean). Inspect the axiom reports for the two library endpoints and the two restatements. Check that the [29 named steps](PROOF_MAP.md) in §3 are reachable from the proofs and that their links match Lean's source positions. Check the file hashes again.

Success ends with `Both statements and the kernel replay passed.` Logs and local reports appear in `drafts/`. The full check can reuse existing build products. For a clean project build, use a fresh extraction with no `.lake/build` and run `python scripts/verify.py --fresh`. The dependency cache may be reused. To experiment with edits, `--development` skips the release hashes and retains the proof checks.

## Inspect just the statements

```sh
lake build
lake env lean -DwarningAsError=true -DautoImplicit=false Check.lean
```

Read the observation rule and the order of policy quantifiers before comparing results. The statements share Lean, Mathlib, the continuous path type and the imported library environment. Replay uses Lean's own kernel and trusts the external dependencies. Neither a second checker nor the optical interpretation is part of this test.

## Rebuild the note

The PDF is included. With a full LaTeX distribution, run these commands in `paper/`. TeX distributions can produce different PDF bytes. Work in a copy to preserve the release checksums.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -jobname=counting-bounds main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -jobname=counting-bounds main.tex
```
