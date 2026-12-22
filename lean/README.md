# Lean verification

[中文](README.zh.md) · [Reading guide](../docs/lean.en.md) · [Verification record](../docs/verification.md) · [Import graph](../docs/modules.md)

The theorem in [AllDimensions.lean](../bridge/AllDimensions.lean) has exactly the type fixed in [Contract.lean](Rotating/Contract.lean). The [acceptance test](CheckAnswer.lean) contains the following line.

```lean
example : Rotating.answer := Rotating.all_dimensions
```

There are no premises supplying an exterior solution, invertible derivative or matching family. The dimension, positive wavenumber and unit direction are prescribed before the two obstacles are chosen. The theorem permits multiple components. It provides a common scattered field with the physical Sommerfeld condition and a uniform far-field expansion. The smaller open set and its closure are each strictly contained in their larger counterparts.

## Read the mathematical statement without the construction

1. [Neutral](check/Neutral.lean) imports only Mathlib. Read `obstacle`, `soundSoft`, `uniqueness` and `counterexamples`. The Laplacian is Mathlib’s operator. Radiation and far-field convergence are uniform on the unit sphere.
2. [Match](check/Match.lean) derives that formulation from the original theorem. `ScatteringTest.rejected` refutes uniqueness for each given wave. It compares closures, so a boundary-only difference cannot qualify.
3. [Examples](../tests/Examples.lean) instantiates dimension three and the first coordinate direction, checks unit amplitude and excludes two degeneracies. A fixed scattered field has a unique profile.
4. [Review](check/Review.lean) collects both formulations and the remaining auxiliary branches as one root for fresh replay.

## Build with Lake

Use the pinned [Lean toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json). The project includes all the required planar sources. The [planar inventory](planar-sources.json) records the upstream commit and SHA-256 for each of 154 files. Preserve LF line endings. Run from this directory, with its sibling `bridge` and `tests` directories present.

```sh
lake exe cache get
lake --no-cache --no-ansi --wfail build FPW Rotating Exterior Checked Joint Independent
lake env lean -DautoImplicit=false -DwarningAsError=true CheckAnswer.lean
lake env lean --root=../bridge -DautoImplicit=false -DwarningAsError=true ../bridge/CheckPlanar.lean
lake env lean --root=check -DautoImplicit=false -DwarningAsError=true check/Match.lean
lake env leanchecker --fresh -v AllDimensions
lake env leanchecker --fresh -v Review
```

The first command needs access to the pinned dependencies and their compiled cache. Omit it when they are already present. Avoid `lake update` during a reproduction. Set `LEAN_NUM_THREADS=2` on memory-limited machines. A fresh replay also rechecks the imported declarations and can take much longer than an incremental build.

PowerShell users can run the full sequence below after obtaining dependencies.

```powershell
./verify.ps1
```

The script checks the planar inventory, builds all targets with strict warnings, checks the build trace using `--no-build`, runs the two audits, regression tests, both original-type checks, the matching proof, the examples and kernel replay. It writes to a new folder under `record/`. The `-NoBuild` option still requires a current build trace. A successful run ends with `ROTATING_VERIFICATION_PASS`.

## Recompile with an empty project output directory

The second method requires Python 3.11 or later, Git, Lean and the compiled third-party dependencies. Run it from this directory.

```sh
python ../tools/rebuild.py -j 2 --threads 2 --replay all
```

The script checks the dependency revisions, rebuilds project modules in dependency order, then invokes the audit scripts. Its Lean search path contains the new output and third-party package outputs. Prior project binaries are excluded. It checks that all primary modules occur in the joint audit and that the separate statement imports no project module. The ordinary replay list is compared with the complete module set. Fresh replay covers the main theorem and the combined review. Source hashes, versions and audit counts are recorded in `result.json` after success.

Use `--packages PATH` for a pre-existing directory of the nine locked dependency checkouts. Use `--out PATH` to choose a new output directory. The default replay setting is `fresh`. Use `--replay all` for the additional module-by-module check. The setting `none` is intended for compilation diagnostics.

## Interpreting the results

The main theorem, its pointwise refutation of uniqueness and both independent endpoints depend only on `propext`, `Classical.choice` and `Quot.sound`. Counting declarations measures audit coverage and includes generated declarations. The check against a standalone problem and the two build methods share the same Lean kernel. They are internal reproducibility checks. See [verification details](../docs/verification.md) for their limits.

## Verify the common components

The [strengthening](../supplement/README.md) has its own type and audit. Using a Lake build, run the following command in this directory.

```sh
python ../tools/check_shared.py
```

For a base produced by `rebuild.py`, supply `--compiled PATH` pointing to its output folder and, if needed, `--packages PATH`. The script compiles the four additional files into a new directory, checks the extra 3 modules and 27 theorem declarations, replays each of the four and runs `leanchecker --fresh -v CheckShared`. This last root includes `Review`. On success it prints `SHARED_VERIFICATION_PASS`.
