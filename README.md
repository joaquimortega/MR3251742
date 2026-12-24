# Formalization of Carroll and Ortega-Cerdà, *The maximum voltage drop in an on-chip power distribution network* (2014)

A Lean 4 / Mathlib formalization of

> T. Carroll, J. Ortega-Cerdà, *The maximum voltage drop in an on-chip power distribution network: analysis of square, triangular and hexagonal power pad arrangements*, European J. Appl. Math. **25** (2014), 531–551. [doi:10.1017/S0956792514000114](https://doi.org/10.1017/S0956792514000114). MR3251742.

Page numbers are those of the journal. The formalization was directed by one of the authors.

The power pads of a chip are discs of radius `ε` centred at the points of a set `Λ ⊂ ℂ`, and the voltage `u` between the pads satisfies `Δu = 1`, `u = 0` on the pads. The paper compares the maximum voltage drop `max(-u)` for the square lattice, the triangular lattice and the vertices of the hexagonal tiling, with the same number of pads per unit of area. With the Weierstrass `σ`-function it gives formulas with explicit error bounds, which show that the triangular arrangement is the best one and the hexagonal arrangement the worst.

## What is proved

All the numbered results of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no result of the literature as a hypothesis**. The values of `σ` that the paper takes from the tables of Abramowitz and Stegun are proved, and the decimals of the constants too.

| Paper | Lean (namespace `VoltageDrop`, `VoltageDrop/Main.lean`) |
|---|---|
| Section 2: the boundary value problem (2.1); negativity; scaling | `wellPosed_lattice`, `wellPosed_hexagonal`; `voltage_neg`; `maxDrop_scale` |
| Section 2: areal densities, (2.2) | `areal_density`, `areal_density_sides` |
| (3.1), (3.2), (3.3) | `maxDrop_square_isBigO`, `maxDrop_triangular_isBigO`, `hexagonal_drop_isBigO` |
| Section 3: order of the arrangements, for all sizes of disjoint pads | `triangular_lt_square`, `square_lt_hexagonal`, `triangular_lt_hexagonal`, `maxDrop_order` |
| Section 4.1: invariance of the lattices | `lattice_invariant_iff` |
| (4.8): quasi-periodicity of `σ` | `quasiPeriodicity` |
| Lemma 1: `ζ` at the half periods | `lemma1_square`, `lemma1_triangular` |
| Lemma 2: the periodic function `h` | `lemma2` |
| Lemma 3, (4.21)–(4.23) | `lemma3`, `lemma3_sums`, `lemma3_values` |
| Theorem 1 | `theorem1` |
| Theorem 2, (4.31)–(4.34) | `theorem2_square`, `theorem2_triangular`, `theorem2_values` |
| The values `σ(b_s)`, `σ(b_t)` | `sigma_centers` |
| Section 5: the hexagonal arrangement | `hexagonal_drop`, `hexagonal_value`, `hexagonal_drop_le_maxDrop` |
| Section 6: the maximum is at the centres of the cells, and only there; the Claim | `location_square`, `location_triangular`, `claim_section6` |

## Statements

- The definitions are in [`VoltageDrop/Defs.lean`](VoltageDrop/Defs.lean) and use Mathlib only. `σ` and `ζ` are defined by the product (4.4) and the series (4.5).
- `IsVoltage P ε u`: `u` is the bounded solution of (2.1) for the pads with centres in `P`. `maxDrop P ε` is the supremum of `-u`.
- `IsParam q d α` is the choice of parameters (4.3): `(4, 1, i)` or `(6, √2/3^{1/4}, e^{πi/3})`.
- **Order of the arrangements.** The error bounds of the paper give the order of the triangular and the square arrangements only for `ε ≤ 0.467`, and (3.3) has no explicit constant; here the order is proved for all `ε` for which the pads are disjoint, with sharper estimates (NOTEBOOK 3).
- **Section 6, triangular lattice.** A direct proof for each `ε` replaces the first part of the argument, a continuation in `ε` of which the paper does not give some details (NOTEBOOK 7).
- What is not formalized (the derivation of the model, measurements, some remarks) is listed in the NOTEBOOK.

## Repository

| Path | Content |
|---|---|
| `VoltageDrop/` | the formalization |
| `VoltageDropChallenge.lean`, `VoltageDropSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | proof documents, one for each group of files, and the report of the quality pass (`QUALITY_PASS.md`) |
| `reviews/` | independent reviews |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build VoltageDrop`: no `sorry`, no warning with the Mathlib standard linter set. `#lint`: 0 errors in 536 declarations.
- The 32 main theorems use only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 32 theorems ([`comparator/last_run.log`](comparator/last_run.log)): their statements are those of [`VoltageDropChallenge.lean`](VoltageDropChallenge.lean), which imports only Mathlib, and the kernel accepts the proofs.
- The definitions, the statements and the proof documents were reviewed by three independent agents before the implementation, and the final statements and texts by a fourth one ([`reviews/`](reviews)). The findings of the fourth one are corrected in the present texts.

## Building

Lean `v4.37.0-rc2`; Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) come through AnalysisToolkit `v0.3.0`, a private library of the same author: without access to it the project cannot be built as it is, but `VoltageDropChallenge.lean` needs only Mathlib.

```sh
lake exe cache get
lake build VoltageDrop
```
