# Verifying the analytic note

Run the commands inside the project containing this file. You need Git, Elan and Python 3.11 or later. The [toolchain](lean-toolchain) selects Lean 4.36.0 and the [lock file](lake-manifest.json) pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The proof requires no optimization solver, interval certificate or external data.

## Clean check

Unpack a new copy if the project already contains `.lake/build`. The dependency cache can be reused.

```sh
lake exe cache get
python scripts/verify.py --fresh
```

For later runs, omit `--fresh`. The verifier leaves the build directory intact. To reduce peak memory use, set `DAG_THREADS` to `1` or `2`.

1. Check [SHA256SUMS](SHA256SUMS), the library file set, the import-only entry file and the independent statements. The checksums detect changes relative to this copy of the manifest. Use a trusted revision to authenticate the manifest itself.
2. Build the 47 library modules with the [locked options](lakefile.toml), including `autoImplicit = false` and `warningAsError = true`. Check dependency revisions and tracked changes in the dependencies.
3. Collect declarations from the [Lean environment](scripts/Inventory.lean), including private and generated constants. Check theorem bodies, compare public theorem axiom reports with `#print axioms` and reject dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
4. [Replay](scripts/Replay.lean) the local modules in dependency order from external imports. Compare the rechecked declarations with the loaded ones. The trusted base includes Lean's kernel and the pinned dependencies.
5. Compile [Check.lean](Check.lean) separately. It spells out the observation model, constants, cost, quantifiers, posterior and click law again. It supplies no declarations to the library. Check the axiom reports for the 18 library endpoints and eight restatements, the proof routes and all 44 source positions in the [proof map](PROOF_MAP.md).

Success ends with `The analytic lower bound, posterior inequalities and kernel replay passed.` Local evidence is written to `drafts/`. No network access is needed once the locked toolchain and dependencies are available.

## Shorter checks

With Python alone, `python scripts/verify.py --sources-only` checks source files and hashes. It skips Lean. To inspect the independent statements after building, run

```sh
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Check.lean
```

## Typeset the papers

Both editions use the same numbering. Run each command twice from `paper/` for page references and bookmarks.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
xelatex -no-shell-escape -halt-on-error proof.tex
```

The Chinese edition uses SimSun, SimHei and Microsoft YaHei where available and otherwise requests Fandol. Its Latin fonts are TeX Gyre Pagella and Heros. The supplied PDFs use the English and Chinese release filenames, `common-zero.pdf` and `common-zero-zh.pdf`. Font substitutions can change the pagination. A kernel replay checks the mathematical declarations. It does not inspect PDF typesetting or establish the relevance of the model to a particular instrument.
