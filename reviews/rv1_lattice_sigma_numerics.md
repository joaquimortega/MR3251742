# Referee 1: `Lattice`, `Sigma`, `Numerics`, `Defs`, Sections 4.1–4.5 of `Main`

Scripts: `scratch/rv1/{num,num2,num3}.py` (mpmath, 25–40 digits), `scratch/rv1/{names,neg}.lean`.

## Verdicts

| Module | Verdict |
|---|---|
| `Defs.lean` | accept |
| A `Lattice/{Basic,Pair}` | accept; minor corrections |
| B `Sigma/{Basic,Periodic,Local}` | accept; minor corrections |
| F `Numerics/{Constants,LatticeSums}` | statements true; **the written proof of `LatticeSums` needs correction (finding 1)** |
| `Main`: `lattice_invariant_iff`, `quasiPeriodicity`, `lemma1_*`, `lemma2`, `lemma3`, `lemma3_values`, `theorem2_values`, `hexagonal_value` | accept; one suggestion (finding 6) |

No blocker. No false statement found. One major (in a proof text, not in a statement).

## Findings

**1. MAJOR. F, `ζ(3)` for `latticeConst_four_mem`: wrong constant and wrong error budget.**
The document takes `N=30` and the upper bound `1/(2x²)-1/(8x⁴)+7/(48x⁶)`, `x=N+1/2`, and claims an error `10⁻¹¹`. The bound is valid, but its error at `N=30` is `9.07·10⁻¹¹`. In `A_4` this is `(π/4)·9.07·10⁻¹¹ = 7.12·10⁻¹¹`, and the whole upper margin is `1.50670301 - A_4 = 7.70·10⁻¹¹`. Only `5.8·10⁻¹²` remains for `π`, `e^{-2π}` and the tail, so an implementer who relies on the stated `10⁻¹¹` will fail at the end.
The next Euler–Maclaurin (midpoint) coefficient is `7/96`, not `7/48`.
*Fix*: replace `7/(48x⁶)` by `7/(96x⁶)`. The termwise inequality `G(n-1/2)-G(n+1/2) ≥ n⁻³` still holds (checked for `n=1..499`), and the error of the upper bound at `N=30` becomes `1.1·10⁻¹³`. Only the upper bound has to be sharp: the lower margin of `A_4` is `9.9·10⁻⁹`, and the lower bound `1/(2x²)-1/(8x⁴)` has error `9.05·10⁻¹¹`. (Keeping `7/48` needs `N≥50`: error `4.4·10⁻¹²`.)
In the same paragraph:
 - (a) "`E`: `m=1,2,3`, the rest `<10⁻⁷`-small" is not enough for a margin of `7.7·10⁻¹¹`. The contributions of `m=1,…,5` to `A_4` are `0.02144`, `9.3·10⁻⁶`, `7.5·10⁻⁹`, `7.8·10⁻¹²`, `9.3·10⁻¹⁵`. Write: "`m=1,2,3` explicitly, the sum over `m≥4` (true value `7.8·10⁻¹²` in `A_4`) bounded by `2·10⁻¹¹`". For `A_6`: `n=1,2,3` explicitly (`-0.0730`, `3.2·10⁻⁵`, `-3.7·10⁻⁸`), the rest is `6.5·10⁻¹¹` against a margin `4.66·10⁻¹⁰`.
 - (b) No bound is written for the tail of `ζ(5)`. Add: `∑_{n>N}n⁻⁵` is between `1/(4x⁴)-5/(24x⁶)` and that plus `49/(192x⁸)` (termwise inequalities checked for `n=1..499`; errors `3.4·10⁻¹³` and `7·10⁻¹⁶` at `N=30`; the coefficient of `ζ(5)` in `A_6` is `0.5236`).

**2. minor. F, `Constants`: the smallest margin is misidentified.** "The third margin is about `8·10⁻¹⁴`" is wrong. The margins are `C_M` `1.6·10⁻¹³`, `C_Y` `8.2·10⁻¹⁴`, `C_H` `2.4·10⁻¹³`, `|σ(b_t)|` `7.2·10⁻¹⁴`. The smallest is the fourth, and there an error `δ` of `C_Y` is multiplied by `2π|σ(b_t)|=4.04`. The target `10⁻¹⁴` for `C_Y` is still sufficient (`4.0·10⁻¹⁴<7.2·10⁻¹⁴`). *Fix*: correct the sentence and state that `C_Y` is needed within `1.7·10⁻¹⁴`.

**3. minor. F, logarithms through `Real.exp_bound'`.** This lemma requires `0≤x≤1`, but `2πC_Y=1.0465>1`, and the exponent of `|σ(b_t)|` is negative (`-0.442`). *Fix*: say "use `exp(x)=exp(x/2)²` for `C_Y`, and `1/exp` for `|σ(b_t)|`". `2πC_M=0.964` and `2πC_H=0.700` are fine.

**4. minor. F, `hexCubicConst_le`: the method works, but the text leaves out what decides it.** In units of `s=d₃` the target is `8.7s³=5.876` (the true sum is `4.455`). The lines at distance `≥2s` give, by the generic bound, at most `1.240`. With one explicit pair on the line `s/2` and one explicit point on the line `s`, plus integrals, the total is `6.014`: **this fails** (constant `2.968`). With two pairs (`s,s,√7s,√7s`) and three points (`s,2s,2s`), and the integral from the last explicit point, the total is `4.836`: constant `2.387`, ample room. *Fix*: state this choice, and add the two missing steps:
 - (a) the sum over the infinitely many lines, `∑_{y}(1/y³+2/(√3y²))` over `y∈{2,5/2,7/2,4,5,…}`, by a telescoping bound (the exact value of `∑1/y²` there is `0.849`; about `0.5` can be lost in the total);
 - (b) summability over `redLattice` and passage to the double sum. A tsum in `ℝ` that is not summable is `0`, so the inequality is then trivial, but the rearrangement into lines needs summability. `IsParam.summable_inv_norm_sub_pow` covers only the two lattices of (4.3), and `hexCubicConst_eq`, `mem_redLattice_iff` are in `Hexagon/Lattice`, which `LatticeSums` does not import. See finding 5.

**5. minor. A, `IsParam.summable_inv_norm_sub_pow`: place and generality.** The document proposes a private `PeriodPair` in `Basic`, which duplicates `pair` of the next file. *Fix*: move it to `Pair` in the general form `(hd : d ≠ 0) (hα : 0 < α.im) (a : ℂ) {s : ℕ} (hs : 2 < s) : Summable fun l : lattice d α ↦ 1 / ‖(l : ℂ) - a‖ ^ s`, and let `LatticeSums` import `Lattice.Pair`. It then applies to `redLattice` too (finding 4b).

**6. minor. `Main.lemma3_values`: (4.22), (4.23) are not stated as printed.** The paper prints `A_4` and `A_6` as double sums; these equalities are only in `Numerics` (`latticeConst_four`, `latticeConst_six`, both correct: `d⁶=8/(3√3)`, `(1/6)(3√3/8)=√3/16`). *Fix*: add the two equalities as conjuncts of `lemma3_values`, or as a theorem `lemma3_sums` in `Main`.

**7. minor. `sigma_neg`: `hd`, `hα` are not needed.** `l ↦ -l` permutes `Λ\{0}` and leaves the factors unchanged, with no convergence. Proved without hypotheses in `scratch/rv1/neg.lean` (standard axioms only). *Fix*: `theorem sigma_neg (d α z : ℂ)`, and in the document replace `weierstrassSigma_neg` by this argument (as for `sigma_mul_lattice`).

**8. minor. Names of library lemmas.** Missing or different:
 - `ZLattice.summable_norm_sub_pow`, `ZLattice.summable`, `summable_norm_pow`: the lemma is `ZLattice.summable_norm_sub_inv_pow` (`finrank ℤ L < n → Summable fun z ↦ ‖↑z - x‖⁻¹ ^ n`).
 - `tsum_eq_add_tsum_subtype`: does not exist. Use `Summable.tsum_eq_add_tsum_ite` or `Summable.tsum_subtype_add_tsum_subtype_compl`.
 - `norm_log_one_sub_sub_self_le`: does not exist; `Complex.norm_log_one_add_sub_self_le` does. The proposed `Complex.norm_log_sub_logTaylor_le` with `n=2` is right (`logTaylor 3 z=z-z²/2`, remainder `|z|³(1-|z|)⁻¹/3`).
 - `map_tprod` "without hypothesis": `Topology.IsClosedEmbedding.map_tprod` or `Function.LeftInverse.map_tprod`. Norm of a product: `Multipliable.norm_tprod`.
 - `ζ(6)`: there is no `riemannZeta_six`. Use `hasSum_zeta_nat` with `k=3` (`bernoulli 6`); `hasSum_zeta_four` exists.
 - `Δ|z|²=4`: `TauCeti.laplacian_norm_sq_of_analyticAt` (`Analysis/Complex/LogOneAddNormSq`) gives it with `f=id`, but there is no compiled `.olean` in the store: build it with `scripts/build_tauceti_module` or compute directly.

 Found, with the content that the documents state: `PeriodPair.{mem_lattice, differentiable_weierstrassSigma, weierstrassSigma_eq_zero_iff, weierstrassSigma_neg, deriv_weierstrassSigma_zero, weierstrassSigma_add_coe, quasiPeriod_eq_two_mul_weierstrassZeta, quasiPeriod_eq_intCast_mul_add, quasiPeriod_legendre, hasSum_weierstrassZeta, hasProdLocallyUniformlyOn_weierstrassFactor_two_div}`, `IsPrimitiveRoot.geom_sum_eq_zero`, `Complex.isPrimitiveRoot_exp`, `Real.tan_pi_div_four`, `Real.tan_pi_div_six`, `tprod_eq_tprod_of_ne_one_bij`, `tsum_subtype_eq_of_support_subset`, `Summable.tsum_finsetSum`, `Multipliable.tprod_finsetProd`, `Equiv.tprod_eq`, `Complex.differentiableOn_dslope`, `Real.rexp_tsum_eq_tprod`, `IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul`, `Polynomial.X_pow_sub_one_eq_prod`, `AnalyticAt.harmonicAt_log_norm`, `EisensteinSeries.qExpansion_identity`, `pi_mul_cot_pi_q_exp`, `Real.exp_bound'`, `Real.pi_gt_d20`. It is true that Mathlib has `log 2` only with 9 decimals.

**9. minor. F: the sums with exponent 1 in the partial fractions.** The document gives the formula `(-2πi)^j/(j-1)!∑r^{j-1}e^{2πirτ}` for `j≥2` only, and `∑_n(τ+n)⁻¹` is not summable over `ℤ`. *Fix*: say that exponent 1 occurs only in the combination `1/(τ̄+n)-1/(τ+n)=D/((τ+n)(τ̄+n))`, which is summable, with sum `-π(cot πτ-cot πτ̄)`, and that the formulas at `τ̄` (not in the upper half-plane) are the conjugates of those at `τ`.

**10. minor. F/NOTEBOOK: `A_4=1.50670300`.** The paper says "correct to eight decimal places" (PDF, (4.22)). The value is `1.50670300992…`, which rounds to `1.50670301`, so the printed number is truncated. The Lean statement (`Ioo 1.50670300 1.50670301`) is the right form, but document F does not record the remark. *Fix*: add the tag NOTEBOOK. (`A_6=0.69020942` is correctly rounded.)

**11. minor. B, header.** Document B covers "(4.4)–(4.26)", README says "(4.4)–(4.20), Lemmas 1, 2, 3". *Fix*: README "(4.4)–(4.26)".

## What was checked

**Errors claimed in the paper.** `q=3` (Section 4.1, p. 537 of the PDF: "only in the cases q = 4 and q = 6"): the claim of error is right. For `α=e^{2πi/3}`, `α²=-α-1`. `q≥3` is the natural hypothesis, since `Im α>0` excludes `q=1,2`.

**Statements, numerically** (`σ`, `ζ` through theta functions, both lattices, random points):
 - (4.7), (4.14)–(4.17), (4.20), `sigma_mul`, `sigma_conj`: errors below `10⁻²³`.
 - (4.11), (4.24), `potential_center_add`: errors of the size of the truncation of the lattice sums.
 - Lemma 3: maximum of the quotient left/right `0.52` (square), `0.92` (triangular). (4.26): maximum `0.995` in the sample; at `w=3/5` it is `0.954`.
 - `abs_potential_center_add_sub_le`: maximum quotient `0.59`.

**Constants.** `C_M=0.153418893205338…`, `C_Y=0.166549975068418…`, `C_H=0.111391075030255…`, `|σ(b_t)|=0.642836690101428…`, `A_4=1.50670300992298…`, `A_6=0.69020942453390…`, `hexCubicConst=2.1989…`: every numerical statement is true.

**Formulas of F.** `C_M=(1/2π)log(2·arcConst 4)`, the two forms of `C_Y`, `C_H=C_Y-log2/(4π)`, both involutions and their fixed points, the two binomial series, `E₄`, `E₆` (three pairs `(x,y)`), and the decompositions of `A_4` and `A_6` all hold to at least 27 digits. Truncation at `n=18` (`q=4`) and `n=11` (`q=6`) gives errors `7.3·10⁻¹⁸` and `5.4·10⁻¹⁹`, much better than needed.

**Junk values.**
 - `potential_add` and the first part of `lemma2` need `z∉Λ`, and have it: at `z=l` the Lean value is `|l|²/4`. The reflections hold for all `z`.
 - Lemma 3 at `z=0`: both logarithms are `log 0=0`, true. No other lattice point satisfies `|z|^q≤3/5`.
 - `sigma_pow` holds at lattice points (both sides `0`). `log_norm_sigma`, `potential_center_add` exclude them; then no factor `1-ζ³/(λ-b)³` vanishes.
 - `summable_inv_norm_sub_pow` with `a∈Λ`: one term is `1/0=0`, harmless. In `sigma_coe_lattice`, `zeta_coe_lattice` the terms at `l=0` are `1` and `1/z`, as the document says.
 - `zeta_first`, `zeta_second`: no denominator vanishes, since `d/2∉Λ`.

**Proofs.** The arguments of A and B were followed line by line and are correct, among them `m²+mn+n²≥m+n` for integers (the minimum of the difference over `ℝ²` is `-1/3`), `α²b=b-d`, the cancellation of exponents in `potential_center_add`, and `1+|w|/2+|w|²/(3(1-|w|))≤1+|w|` for `|w|≤3/5`. They are those of the paper, except the expansion at the centre of a triangle, for which the paper gives no proof (reason stated in B).

**`Defs`.** Agrees with (4.2)–(4.5), (4.18), Lemma 3, (4.32), (4.34) and Section 5. `|A|²/8=1/(6√3)`; `R` has side `√3d₃` and lies in `BR`. The simplified form of (4.14) in `zeta_first_eq`, `zeta_second_eq` is equivalent to the printed one and is explained in the docstring.

**Not checked:** the statements of `Main` outside Sections 4.1–4.5 and the documents C, D, E, G, H, except where F uses `Values`.
