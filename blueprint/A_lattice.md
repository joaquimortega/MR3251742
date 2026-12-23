# A. `Lattice/{Basic, Pair}`
Paper: Section 4.1, (4.1)–(4.3), (4.10). `Λ = lattice d α = {md + nαd}`; `IsParam q d α` has the two cases `(4,1,i)` and `(6, √2/3^{1/4}, e^{πi/3})`.

## `Basic`, general lattices
- Group properties: direct from the definition (`m,n ↦ m±m', n±n'`).
- `mul_mem_lattice_mul_iff`: `cz = m(cd)+nα(cd) ⟺ z = md+nαd` after division by `c`.
- `forall_mul_mem_lattice_iff` (`d ≠ 0`): if `αΛ⊆Λ`, apply it to `αd ∈ Λ`: `α²d = jd + kαd`; divide by `d`. Conversely `α(md+nαd) = mαd + n(kα+j)d = (nj)d + (m+nk)αd`.
- `exists_sq_eq_iff`. `α=e^{iθ}`, `θ=2π/q ∈ (0,π)` for `q≥3`, so `Im α = sin θ ≠ 0`. From `α²=kα+j`: imaginary parts `2cosθ sinθ = k sinθ`, so `k = 2cosθ`. Conversely if `2cosθ=k∈ℤ`, then `α² = 2cosθ α - 1` (`α+ᾱ=2cosθ`, `αᾱ=1`), `j=-1`. So the claim is `2cos(2π/q)∈ℤ ⟺ q∈{3,4,6}`. Values: `q=3`: `-1`; `4`: `0`; `6`: `1`. For `q=5`: `π/3<2π/5<π/2`, so `0<2cos<1`. For `q≥7`: `0<2π/q<π/3`, so `1<2cos<2`. NOTEBOOK: the paper says that only `q=4,6` are possible; for `q=3`, `α²=-α-1`, and `Λ` is again the triangular lattice.

## `Basic`, the two lattices
Make case distinctions `cases h`. Useful explicit values: `exp(π/3·I) = 1/2 + (√3/2)I`; `triSide² = 2/√3`; `triSide>0`; `triSide ≥ 1` since `2/√3≥1`.
- `eq_exp`: `2πI/4 = π/2·I`, `2πI/6 = π/3·I`. `isPrimitiveRoot`: `Complex.isPrimitiveRoot_exp`.
- `sq_mul_im`: `1·1`, `(2/√3)(√3/2)`. `sq_sub_one`: `α²-1 = α(α-ᾱ)` because `|α|=1`.
- `sum_inv_pow`: `α⁻¹` is a primitive root of order `q>1` (`IsPrimitiveRoot.geom_sum_eq_zero`). `sum_inv_pow_two_mul`: `(α²)⁻¹ ≠ 1` (as `q>2`), `(α^{-2})^q=1`; geometric sum `(x^q-1)/(x-1)=0`.
- `mul_mem_iff`: `⇐`: `forall_mul_mem_lattice_iff` with `α²=-1` or `α²=α-1`; `⇒`: apply `⇐` `q-1` times, `α^{q-1}αz=z`. `conj_mem_iff`: `ᾱ = -α` (square), `ᾱ = 1-α` (triangular); `conj` is an involution.
- `le_norm`: `|md+nαd|² = d²(m²+n²)` or `d²(m²+mn+n²)`; a nonzero integral positive definite form is `≥1`.
- `exists_norm_sub_le`: write `z = (x+yα)d` with `x,y` real (`y = Im z/(d Im α)`), `m=round x`, `n=round y`; `|x-m|,|y-n|≤1/2`, so `|z-l| ≤ d(1/2+1/2)`.
- `finite_inter_closedBall`: from `Lattice/Pair` one has a `ℤ`-lattice (discrete, closed), or directly: `|z|≤R` bounds `m,n`. In this file do it directly: `|Im z| = |n| d Im α`, `|m|d ≤ |z|+|n|d`.
- `summable_inv_norm_sub_pow`: Mathlib `ZLattice.summable_norm_sub_pow`-type lemmas for `ZLattice`/`Submodule.span ℤ` (search `summable_norm_pow`, `ZLattice.summable`), or compare with `EisensteinSeries.summable_norm...`. For the span use a private `PeriodPair`; importing `Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass` is allowed (it is in `Mathlib`).

## `Basic`, the centres
`b = center q d = (d/2)(1+i tan(π/q))`, `tan(π/4)=1`, `tan(π/6)=1/√3` (`Real.tan_pi_div_four`, `Real.tan_pi_div_six`); `e^{πi/6} = √3/2+i/2`.
- `norm_center_six_sq`: `(d²/4)(1+1/3) = d²/3 = 2/(3√3)`.
- `center_notMem`: its imaginary part is `d/2` (`Im Λ = ℤd`) or `d/(2√3)` (`Im Λ=ℤ d√3/2`).
- `mul_conj_center`: `b = |b|e^{iπ/q}`, `α=e^{2πi/q}`; or by the two explicit cases.
- `2b_s = 1+i`, `3b_t = d(3/2 + i√3/2) = d+αd`.

## `Pair`
- `pair`: `d`, `αd` are independent over `ℝ` as `Im α>0` (`LinearIndependent.pair_iff`).
- `coe_lattice_pair`: `PeriodPair.mem_lattice`.
- `sigma_coe_lattice`: `L.weierstrassSigma z = z ∏' l : L.lattice, weierstrassFactor 2 (z/l)`; the factor of `l=0` is `weierstrassFactor 2 0 = 1` (Lean: `z/0=0`); `weierstrassFactor 2 w = (1-w)exp(w+w²/2)` (`Complex.logTaylor` at order 3, or a lemma of Tau Ceti's file `ElementaryFactor`). The product over `L.lattice` with a factor `1` at `0` is the product over the nonzero points: `tprod_subtype`/`tprod_eq_tprod_of_ne_one_bij`-type lemma (multiplicative version of `tsum_subtype_eq_of_support_subset`), which needs no convergence.
- `zeta_coe_lattice`: `L.weierstrassZeta z = ∑' l, (1/(z-l)+1/l+z/l²)`; the term `l=0` is `1/z` (Lean: `1/0=0`). Convergence: `PeriodPair.hasSum_weierstrassZeta`. Split off one term: `Summable.tsum_eq_add_tsum_ite` or `tsum_eq_add_tsum_subtype`.
