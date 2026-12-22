# E1485 · The possible orders of finite weak central groupoids

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25396097.svg)](https://doi.org/10.5281/zenodo.25396097)

> **Prior work.** Alex Meiburg proved this theorem first. [Their Lean proof](https://github.com/Timeroot/equational_theories/blob/ae4e42129aa5f8a7d8dec220d81b26fe478e803e/equational_theories/Spectrum/WeakCentralSpectrum.lean) and [written proof](https://github.com/Timeroot/equational_theories/blob/ae4e42129aa5f8a7d8dec220d81b26fe478e803e/docs/1485_finite_spectrum_theorem.md) are in a [commit dated 21 September 2026 (UTC)](https://github.com/Timeroot/equational_theories/commit/ae4e42129aa5f8a7d8dec220d81b26fe478e803e), about three months before this repository. This is a later proof of the same theorem, and we claim no priority. Version 1.0.0 did not credit Meiburg's work.
>
> **Status.** Lean 4.15.0 checks the main theorem (`E1485.order_fin`, `E1485.order_iff`) with only the axioms `propext`, `Classical.choice` and `Quot.sound`. No human mathematician has refereed the paper yet. The appendix that classifies full rows is not formalized. An Indago claim-by-claim audit is in progress.

The theorem concerns the order question for equation E1485 posed by the [Equational Theories Project](https://teorth.github.io/equational_theories/), which Meiburg's proof had already answered. A nonempty finite magma satisfying x = (y⋆x)⋆(x⋆(z⋆y)) has order m² or 2m², and every such order occurs.

To cite this work, use the concept DOI [10.5281/zenodo.25396097](https://doi.org/10.5281/zenodo.25396097), which always resolves to the latest version (v1.0.0 is [10.5281/zenodo.25396098](https://doi.org/10.5281/zenodo.25396098)), or [CITATION.cff](CITATION.cff) (GitHub's "Cite this repository" button). The paper is under CC BY 4.0 and the code is under MIT. See [LICENSE](LICENSE).

[paper.md](paper.md) is the manuscript. The formal proof is [E1485.lean](E1485.lean). It uses only the Lean 4.15.0 standard library. The computations are supplementary and are never imported by Lean.

## Review the statement first

- `E1485.order_fin` takes a positive n, a binary operation on Fin n and exactly the identity in the project question. It proves n is a positive square or twice one.
- `E1485.order_iff` proves both directions, including actual witnesses. `Realized n` requires an inhabited carrier with an exhaustive duplicate-free list of length n and an operation satisfying `Law`. Inspect these definitions alongside the theorem.
- `E1485.Model.claim2` proves exact doubling. A predecessor is eligible if it admits a bad continuation. This is equivalent to the strict inequality used in the paper. The code maximizes over the eligible predecessors directly.
- `E1485.Model.spectrum` proves the additional conclusion about all fiber sizes. The output files list the dependencies of all four declarations.
- The appendix on classifying full rows, the experiments, and priority claims are outside the Lean proof. The project sources and problem statement are in [source_problem.md](source_problem.md).

## Reproduce each output directly

Run from this directory. No Mathlib, Lake project, npm packages or network are needed once the two runtimes are installed. The pinned `lean-toolchain` selects Lean 4.15.0 under Elan. Node.js 16 or newer is sufficient. Standard output of each command is the corresponding shipped file, including its trailing newline.

```sh
lean -DwarningAsError=true E1485.lean > axioms.actual
node symbolic.js > symbolic.actual
node finite.js > finite.actual
cmp axioms.txt axioms.actual
cmp symbolic.txt symbolic.actual
cmp finite.txt finite.actual
```

If Node is absent from PATH, use the following commands. The resolver honors an explicit NODE setting, then checks PATH, common installation directories and local app runtimes. Set NODE to an absolute executable path to select a specific runtime.

```sh
NODE="$(./node-path.sh)"
"$NODE" symbolic.js > symbolic.actual
"$NODE" finite.js > finite.actual
cmp symbolic.txt symbolic.actual
cmp finite.txt finite.actual
```

## Run the complete check without changing the expected files

```sh
./reproduce.sh > combined.actual
cat axioms.txt symbolic.txt finite.txt | cmp - combined.actual
```

Use `./reproduce.sh --lean-only` to verify the theorem without Node. Use `./reproduce.sh --js-only` for the two supplementary checks. The script sends version information and progress to stderr. It honors LEAN_BIN and NODE. A POSIX shell, grep, mktemp and diff are needed only for the wrapper. If executable permissions were discarded during extraction, run `chmod +x reproduce.sh node-path.sh` first.

## What the outputs measure

- [axioms.txt](axioms.txt) reports only `propext`, `Classical.choice` and `Quot.sound`. The wrapper treats Lean warnings as errors, checks for unfinished proofs and compares the entire report.
- [symbolic.js](symbolic.js) prints [symbolic.txt](symbolic.txt). Each group recomputes congruence closure with no instances of E1485 as a negative control. Every goal must pass in the positive run and every group must lose at least one goal in the control. The final group assumes the maximality consequence proved in Lean.
- [finite.js](finite.js) prints [finite.txt](finite.txt). It enumerates labeled tables of orders 1–4 with pruning, checks five baseline examples, and builds four examples whose graph invariant excludes products of the benchmark families. The switched examples have orders 8, 16, 32 and 64. The field `extreme` counts paths meeting the selection rule in Claim 2. The field `strict` counts bad paths with more than double the original fiber size.
