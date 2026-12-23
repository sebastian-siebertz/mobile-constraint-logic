# Mobile constraint logic and token sliding on outerplanar graphs

**Amer E. Mouawad and Sebastian Siebertz**

[Read the paper (PDF)](paper/mobile-constraint-logic.pdf) · [LaTeX source](paper/main.tex) · [Proof map](PROOFS.md) · [Check the proofs](#reproduce-the-checks)

[Zenodo archive for all versions](https://doi.org/10.5281/zenodo.25497913) · [GitHub releases](https://github.com/sebastian-siebertz/mobile-constraint-logic/releases)

We prove that token sliding is PSPACE-complete on outerplanar graphs of pathwidth at most five. This settles the case of treewidth two. The proof introduces mobile constraint logic as an intermediate reconfiguration problem.

**Which proof does Lean check?** The Lean files formalize the reductions in the [original paper](https://github.com/sebastian-siebertz/mobile-constraint-logic/blob/v1.0.0/paper/mobile-constraint-logic.pdf). The revised paper proves the same main result with a different score test, switch costs and two-path interlock. The Lean proofs do not cover these changes or the new slide-by-slide argument.

[**The main reachability theorem**](Mobile/Main.lean) starts with two valid words of equal length over a nonempty finite alphabet. It constructs a finite graph and two equal-size independent sets. The words are reconfigurable exactly when the sets are connected by token slides. Lean also verifies a noncrossing vertex order, pathwidth at most five and a polynomial vertex bound for that same graph.

## Results

All names in this table are in the `Mobile` namespace. The [proof map](PROOFS.md) follows the original paper section by section.

| Manuscript result | Lean entry points |
| --- | --- |
| MCL with bandwidth at most six and unary numbers | [Input.original_construction](Mobile/CompileMCL.lean), [Input.restrictions](Mobile/Restrictions.lean) |
| MCL with costs one and two, budgets one and pathwidth at most four | [Input.unit_reduction](Mobile/SmallResult.lean), [Input.binary_construction](Mobile/CompileMCL.lean) |
| General reduction from unary outerplane MCL to token sliding | [General.reduction and General.cycle_reduction](Mobile/GeneralSize.lean) |
| Token sliding on outerplanar graphs of treewidth at most two and pathwidth at most five | [Input.reduction](Mobile/Main.lean), [Drawing.treewidth_two](Mobile/Treewidth.lean), [Input.construction](Mobile/CompileTime.lean) |
| Complexity conclusions | [Complexity.complete](Mobile/Completeness.lean), [Complexity.Targets](Mobile/Hardness.lean) |

## Scope of verification

**External input.** The hardness transfer takes the fixed-digraph H-word hardness theorem of [Wrochna, Theorem 3](https://arxiv.org/abs/1405.0847) as an explicit hypothesis. The first-stage reduction supplies a pair of valid words, a work bound and the equivalence for the source language. The Lean proof composes this stage with the three concrete generators. The direct reachability and geometry theorems are independent of this hypothesis.

**Resource model.** The construction proofs count list visits, emitted records, unary marks and unit-cost operations on indexed tables and integers. For a fixed alphabet the resulting bounds are quartic for the two MCL outputs and quintic for the sliding output. The general unary simulation has a quadratic bound in its own input measure. The [decision procedures](Mobile/Decision.lean) use deterministic midpoint search. Lean proves correctness and a quadratic bound in the [depth-first register model](Mobile/Memory.lean). These statements concern the specified algorithms and cost models. A translation to a bit-level Turing machine, actual Lean evaluation time and runtime memory usage are outside the proofs.

**Graph conventions.** The repository uses noncrossing orders for outerplanarity, filled elimination for treewidth, and finite ordered bags for pathwidth. The general simulation takes a [combinatorial description of the outer face](Mobile/BoundaryWalk.lean) that allows repeated corners and bridges. The word reduction constructs its own order. See [the proof map](PROOFS.md) for choices that differ from the presentation in the original paper.

## Reproduce the checks

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root run

~~~sh
lake exe cache get
./check.sh
~~~

The cache download is optional. The first build without it compiles the necessary Mathlib dependencies from source. The toolchain file pins Lean 4.37.1. Use the committed Lake manifest for the exact Mathlib revision and transitive dependencies.

[check.sh](check.sh) checks that the root module imports every Lean file in [Mobile](Mobile), builds the library with warnings treated as errors, runs the [axiom audit](Audit.lean) and executes the [smoke tests](Smoke.lean) and [full generator test](GeneratorCheck.lean). The audit inspects transitive dependencies of each safe project declaration. Its allowlist consists of `propext`, `Classical.choice` and `Quot.sound`. GitHub Actions runs the checks on pushes and pull requests.

To inspect the statements directly, open a scratch file in this project with the following contents.

~~~lean
import Mobile

#check Mobile.Input.reduction
#check Mobile.Input.unit_reduction
#check Mobile.General.reduction
#check Mobile.Complexity.complete
#print axioms Mobile.Input.reduction
#print axioms Mobile.Complexity.complete
~~~

## Running the generator

Use `Input.fast` for the array implementation. [Cached](Mobile/Cached.lean) proves that the complete output agrees with `Input.run`, including list order. [GeneratorCheck.lean](GeneratorCheck.lean) gives a runnable example. Even the empty word over a one-symbol alphabet produces 523,416 vertex records and 823,026 edge records. The construction permits repeated names. Those numbers count records before deduplication.

## Paper and citation

Run `./paper/build.sh` from the repository root with a full TeX Live installation including latexmk, pdfLaTeX and BibTeX. The script builds the PDF in a temporary directory and copies it into [paper](paper) after checking the log. The figures are drawn in TikZ.

Please cite Amer E. Mouawad and Sebastian Siebertz, *Mobile constraint logic and token sliding on outerplanar graphs* (2026). See [CITATION.cff](CITATION.cff) for machine-readable metadata.

## Provenance and licence

The current paper is based on Overleaf revision `5cbeb3a8840be325c36a4978cf8b67c0077c021b`. Zenodo archives the [original manuscript and formalization](https://doi.org/10.5281/zenodo.25497914) from [v1.0.0](https://github.com/sebastian-siebertz/mobile-constraint-logic/tree/v1.0.0). The Lean proofs are unchanged from version 1.0.0. The formalization was developed with AI assistance. Manuscript authorship does not imply author review of every formal definition.

The Lean code, scripts and project documentation are licensed under the [Apache License 2.0](LICENSE). The paper, its LaTeX source and figures are © 2026 Amer E. Mouawad and Sebastian Siebertz. All rights reserved.
