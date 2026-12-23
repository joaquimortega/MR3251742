# B. `Sigma/{Basic, Periodic, Local}`
Paper: (4.4)–(4.26), Lemmas 1–3; Section 5 (expansion of `v_R` at `A`). `L` = `pair d α`; every fact about `σ`, `ζ` is transported with `coe_lattice_pair`, `sigma_coe_lattice`, `zeta_coe_lattice`.

## `Basic` (general lattice)
- Entire, zeros, odd: `PeriodPair.differentiable_weierstrassSigma`, `weierstrassSigma_eq_zero_iff`, `weierstrassSigma_neg`.
- `exists_sigma_eq_mul`: `s = dslope σ 0`; `s(0)=σ'(0)=1` (`deriv_weierstrassSigma_zero`); `dslope` of an entire function is entire (`Differentiable`… `differentiableOn_dslope`).
- `sigma_mul_lattice`: from the definition: the bijection `l ↦ cl` from `Λ\{0}` to `cΛ\{0}` leaves the factors unchanged (`Equiv.tprod_eq`).
- (4.6): `weierstrassSigma_add_coe` with `(a,b)=(1,0)`, `(0,1)`, and `quasiPeriod l = 2ζ(l/2)` (`quasiPeriod_eq_two_mul_weierstrassZeta`).
- (4.7) `legendre`: `PeriodPair.quasiPeriod_legendre`: `η(d)αd - η(αd)d = 2πi`; divide by 2. `Im(αd/d)=Im α>0`.
- (4.8): `weierstrassSigma_add_coe` and additivity of `quasiPeriod` (`quasiPeriod_eq_intCast_mul_add`). (The paper derives it from (4.6), (4.7) by induction; Tau Ceti has done this.)

## `Periodic`
- **(4.11)** as in the paper. `T_k = ∑'_{λ≠0}(1/(d/2-α^kλ)+1/(α^kλ)+(d/2)/(α^{2k}λ²))` equals `T_0` for each `k<q`, since `λ↦α^kλ` permutes `Λ\{0}` (`mul_mem_iff`). So `T_0 = q⁻¹∑_k T_k = q⁻¹∑'_λ∑_k(…)` (finite sum of convergent sums, `Summable.tsum_finsetSum`), and the two last terms cancel in the sum over `k` by (4.10). `η₁ = 2/d + T_0`.
- **(4.12)**: the same with `αd/2`; `∑_k 1/(αd/2-α^kλ) = α⁻¹∑_k 1/(d/2-α^{k-1}λ)`, and the sum over `k` mod `q` is invariant under the shift (`Finset.sum_range_succ'`, `α^q=1`).
- `zeta_first_eq`, `zeta_second_eq`: (4.13) `η₁=αη₃`; Legendre `αdη₁-dη₃=iπ`; so `dη₃(α²-1)=iπ`; `α²-1=2i(Im α)α` and `d²Im α=1` give `η₃ = πdᾱ/2`, `η₁=πd/2`.
- **(4.17)** `sigma_add`: `2mη₁+2nη₃ = π(md+nᾱd)=πλ̄` in (4.8). `norm_sigma_add`: `|exp w|=exp(Re w)`, `Re(πλ̄z)+π|λ|²/2 = (π/2)(|z+λ|²-|z|²)`.
- `sigma_mul`: reindex the product by `λ↦αλ`, `σ(αz)=αz∏'(1-αz/(αλ))… `; or `sigma_mul_lattice` with `c=α` and `lattice (αd) α = lattice d α`. `sigma_conj`: conjugation is a continuous multiplicative map (`Function.Injective.map_tprod`-type lemma, or `conjCLE`/`starRingEnd` homeomorphism: `Homeomorph`/`MulEquiv` version `map_tprod` without hypothesis) and permutes `Λ\{0}`. **(4.20)**: `sigma_mul` `2k` times, then `sigma_conj`, as in the paper.
- `potential_add`: logarithm of `norm_sigma_add`, `σ(z)≠0` for `z∉Λ`. The other invariances hold for all `z`, since `|σ|` is invariant.
- `contDiffAt_potential`, `laplacian_potential`: `log|σ|` is harmonic near `z∉Λ` (`AnalyticAt.harmonicAt_log_norm`), `Δ|z|²=4` (a computation in the basis `1,i`; look in Tau Ceti `Harmonic/`, `laplacian_norm_sq`, and in AnalysisToolkit `Complex.Wirtinger`).
- `exists_abs_potential_le`: `K={z:|z|≤d, ∀λ |z-λ|≥ε}` is compact and `h` is continuous there. For `z` in the set take `λ` with `|z-λ|≤d` (`exists_norm_sub_le`); `h(z)=h(z-λ)`, `z-λ∈K`.

## `Local`
- **(4.24)**: multiply the `q` products `σ(α^{-k}z)α^k=σ(z)`: `σ(z)^q=z^q∏'_λ∏_k(1-z/(α^kλ))exp(z/(α^kλ)+z²/(2α^{2k}λ²))` (`Multipliable.tprod_finsetProd`; the product converges by `PeriodPair.hasProdLocallyUniformlyOn_weierstrassFactor_two_div`), the exponentials cancel by (4.10), and `∏_{k<q}(1-w/α^k)=1-w^q` (`IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul` or `X_pow_sub_one_eq_prod`).
- **(4.25)**: `log` of a convergent product with non-zero factors: `∑'|z^q/λ^q|<∞` (`summable_inv_norm_sub_pow`, `q>2`), so `∑' log|1-w_λ|` converges absolutely and `exp` of it is the product of the moduli (`Real.rexp_tsum_eq_tprod`-type lemma; `norm_tprod`/continuity of the norm).
- **(4.26)**: `|log|1-w||=|Re log(1-w)|≤|log(1-w)|`; Mathlib: `Complex.norm_log_one_add_sub_self_le`/`norm_log_one_sub_sub_self_le` type bound `|log(1-w)+w|≤|w|²/(2(1-|w|))`, and `1/(2(1-|w|))≤5/4` is not enough. Use one more term as the paper: `|w|(1+|w|/2+(|w|²/3)/(1-|w|))≤|w|(1+|w|)` because `|w|/(3(1-|w|))≤1/2` for `|w|≤3/5`: `norm_log_sub_logTaylor_le` with `n=2`. 
- **Lemma 3**: `|λ|≥1` so `|w_λ|≤|z|^q≤3/5`; `|λ|^{-2q}≤|λ|^{-q}`. The case `z∈Λ`: then `z=0` because `|z|<1≤|λ|`; both logarithms are `log 0=0` in Lean and the inequality holds.
- **`potential_center_add`** (`q=6`, `b=b_t`, `ω=α²`, `1+ω+ω²=0`). Rotation about `b`: `h(b+ωζ)=h(b+ζ)`, since `ωb = b - d'` with `d'∈Λ` (`ωb-b=(α²-1)b`; explicitly `α²b=b-d`), `h(b+ωζ)=h(ωb+ωζ+d)=h(ω(b+ζ))=h(b+ζ)`. For each `ζ`, dividing the products: `σ(b+ζ)/σ(b)=∏_{λ∈Λ}(1-ζ/(λ-b))·exp(ζ/λ+(2bζ+ζ²)/(2λ²))`, where the factor of `λ=0` is `1+ζ/b` (exponential `1`, in Lean automatically as `1/0=0`): `(1-(b+ζ)/λ)/(1-b/λ)=1-ζ/(λ-b)`. Multiply for `ζ,ωζ,ω²ζ`: the exponents are linear combinations of `∑ω^k=0`, `∑ω^{2k}=0`, and `∏_k(1-ω^kw)=1-w³`. So `∏_kσ(b+ω^kζ)=σ(b)³∏'_λ(1-ζ³/(λ-b)³)`. Take `log|·|`, use `∑_k|b+ω^kζ|²=3|b|²+3|ζ|²` and that the three values `h(b+ω^kζ)` agree, and divide by 3.
  Convergence: `∑|λ-b|^{-3}<∞`. The factors are non-zero since `b+ω^kζ∉Λ`.
- `abs_potential_center_add_sub_le`: `|λ-b|≥|b|` (`b` has distance `|b|` to the nearest lattice points: `b_t` is the circumcentre; prove `|λ-b|²≥|b|²` from `|λ|²≥2Re(λb̄)`: with `λ=(m+nα)d`, `2Re(λb̄)=d²(m+n)`, and `m²+mn+n²≥m+n` for integers). Hence `|w|=|ζ|³/|λ-b|³≤1/8`, `b+ζ∉Λ`, and (4.26) gives `|log|1-w||≤(9/8)|w|`.

This lemma replaces "We can actually prove that `v_R(z)=v_R(A)+|z-A|²/8+O(ε³)`" of Section 5, which has no proof in the paper; the argument is the one of (4.24)–(4.26).
