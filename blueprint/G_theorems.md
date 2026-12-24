# G. `Bounds`, `Comparison`, `Density`, `Main`
Paper: Theorems 1, 2, (3.1), (3.2), Sections 2, 3.

## `Bounds`
- `exists_isVoltage`: `LocFinite.exists_isVoltage` with `v=potential Λ`: `Ω∩Λ=∅` (`ε>0`), `C²`, `Δv=1` (`laplacian_potential`), bounded on the closure (`exists_abs_potential_le`, `le_norm_sub_of_mem_closure`).
- `pow_le`: `(1/2)⁴`, `(triSide/2)⁶=(1/64)·8/(3√3)`.
- **Theorem 1** `abs_sub_potential_le_of_forall` (any bound `M` on the circle), and `abs_sub_potential_le` with Lemma 3. `v(z)=h(z)+(1/2π)logε-ε²/4`. `h_ε=u-v`. On `∂Ω`: `z=λ+w`, `|w|=ε` (`exists_norm_sub_eq`), `h(z)=h(w)` (Lemma 2; `w∉Λ`: `0<|w|<d`; for `ε^q≤3/5`, `ε<1≤d`), so `v(z)=-(1/2π)(log|σ(w)|-log|w|)`, `|v(z)|≤M/2π`; `M=A_q(ε^q+ε^{2q})` by Lemma 3. `IsVoltage.abs_sub_le`. (The paper goes back to a cell with the symmetries of `h_ε` to have a compact set; the maximum principle for bounded functions of document C makes this unnecessary.)
- `maxDrop_eq`: by uniqueness (`eqOn`) the set in the definition is `{-u(z):z∈Ω}`, with greatest element `-u(b)` (`IsGreatest.csSup_eq`). `neg_le_maxDrop`: the set is bounded above (`u` bounded), `le_csSup`.
- `abs_maxDrop_sub_le`: `maxDrop=-u(b)` (`IsVoltage.center_le`), Theorem 1 at `z=b`, `log(1/ε)=-logε`. `abs_maxDrop_square_sub_le_sharp`: the same with `abs_log_norm_sigma_square_sub_le`.

## `Density`
`tendsto_ncard_lattice`: Mathlib `ZLattice.covolume.tendsto_card_le_div'` with `X=univ`, `F x=‖x‖²` (`finrank ℝ ℂ=2`; limit in real `c`, then `c=R²`), limit `π/covolume` (volume of the unit disc). The covolume of `lattice d α` is `|d|²Im α`: `PeriodPair.covolume_lattice : covolume L.lattice = |(conj ω₁ * ω₂).im|`, with the explicit import `TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume` (compiled). `IsParam`: `d²Im α=1`. `tendsto_ncard_hexagonal`: `R_s=lattice(√3sβ)α⊆BR_s=lattice s α` (`√3β=1+α`, as `redLattice_subset`), `ncard(BR_s∩B)-ncard(R_s∩B)`, densities `2/(√3s²)` and `2/(3√3s²)`. For `s=hexSide`, `s²=4/(3√3)`: density `1`.

## `Main`
Corollaries. `wellPosed_*`: existence and `IsVoltage.eqOn`. `maxDrop_scale`: `IsVoltage.scale` with `r` and `r⁻¹` gives a bijection of the solutions; `region`; the set is multiplied by `r²`; `Real.sSup_smul_of_nonneg`.
- `lattice_invariant_iff`: `forall_mul_mem_lattice_iff` and `exists_sq_eq_iff`.
- `lemma1_*`: `zeta_first_eq`, `zeta_second_eq`; `triSide/2=1/(√2·3^{1/4})`.
- `theorem2_*`: `abs_maxDrop_sub_le`, `potential_center_*`. `(3.1)`: `ε⁴+ε⁸≤2ε³` for `ε<1`.
- **Comparisons.** The paper says that the bounds of Theorem 2 give the order "for all pad sizes"; with (4.31) and (4.33) this is true only for `ε≤0.467` (NOTEBOOK), so the sharp estimates are used. All the errors are increasing in `ε`; bound them by the values at the end of the interval. `E_S(ε)`, `E_T(ε)=A_6(ε⁶+ε¹²)`, `E_H(ε)` are the errors multiplied by `2π`.
  - `triangular_lt_square`: `C_Y-C_M=0.0131310` (`theorem2_values`); at `ε=1/2`: `E_S+E_T≤0.07721`, divided by `2π`: `0.012287`. `1/2<triSide/2`.
  - `square_lt_hexagonal`: `C_M-C_H=0.0420278`; at `ε=hexSide/2`, `ε⁴=1/27`, `ε³≤0.08443`, `w=1/8`, `hexCubicConst≤5/2`: `E_S+E_H≤0.25842`, divided by `2π`: `0.041128`. `hexSide/2<1/2`. (`abs_hexagonal_sub_le_sharp`, `abs_maxDrop_square_sub_le_sharp`.)
  - `triangular_lt_hexagonal`: `C_Y-C_H=log2/(4π)=0.0551589`, errors `0.0413` with the simple estimates.
  - `maxDrop_order`: existence of `u` (`exists_isVoltage_hexagonal`) and `hexagonal_drop_le_maxDrop`.
- `voltage_neg`: `IsVoltage.neg`. `areal_density_sides`: `tendsto_ncard_lattice`, `tendsto_ncard_hexagonal`. `lemma3_sums`: `latticeConst_four`, `latticeConst_six`. `hexagonal_value`: `hexConst_eq_sigma`, `Numerics/Constants`.
- `location_*`: `center_mem_region`, `maxDrop_eq`, `eq_center_iff`, `center_four`, `center_six`; for the square `z+b∈Λ ⟺ z-b∈Λ` as `2b∈Λ`.
- `claim_section6`: `z` in the closed triangle, `u(z)=u(b)` would give `z=±b+λ`; the only such point in the triangle is `b`: in the coordinates `z=(x+yα)d`, `x,y≥0`, `x+y≤1`, `b=(1/3,1/3)`; `(1/3+m,1/3+n)`: `m=n=0`; `(-1/3+m,-1/3+n)`: `m,n≥1`, sum `≥4/3>1`.

## Implementation notes
- `Density` imports `VoltageDrop.Lattice.Pair` (to use `PeriodPair.covolume_lattice` and the discreteness of the lattice).
- `Comparison`: the errors in the three comparisons are bounded by lemmas, one for each comparison, with the constants `2π (C_Y - C_M) ≥ 6.28 · 0.0131`, `2π (C_Y - C_H) ≥ 6.28 · 0.055`, `2π (C_M - C_H) ≥ 6.28 · 0.042`.
