# G. `Bounds`, `Density`, `Main`
Paper: Theorems 1, 2, (3.1), (3.2), Sections 2, 3.

## `Bounds`
- `exists_isVoltage`: `LocFinite.exists_isVoltage` with `v=potential Λ`: `Ω∩Λ=∅` (`ε>0`), `C²`, `Δv=1` (`laplacian_potential`), bounded on the closure (`exists_abs_potential_le`, `le_norm_sub_of_mem_closure`).
- `pow_le`: `(1/2)⁴`, `(triSide/2)⁶=(1/64)·8/(3√3)`.
- **Theorem 1** `abs_sub_potential_le`. `v(z)=h(z)+(1/2π)logε-ε²/4`. `h_ε=u-v`. On `∂Ω`: `z=λ+w`, `|w|=ε` (`exists_norm_sub_eq`), `h(z)=h(w)` (Lemma 2; `w∉Λ`: `0<|w|`, `|w|<1` because `ε^q≤3/5`), so `v(z)=-(1/2π)(log|σ(w)|-log|w|)`, `|v(z)|≤(A_q/2π)(ε^q+ε^{2q})` by Lemma 3. `IsVoltage.abs_sub_le`. (The paper goes back to a cell with the symmetries of `h_ε` to have a compact set; the maximum principle for bounded functions of document C makes this unnecessary.)
- `maxDrop_eq`: by uniqueness (`eqOn`) the set in the definition is `{-u(z):z∈Ω}`, with greatest element `-u(b)` (`IsGreatest.csSup_eq`). `neg_le_maxDrop`: the set is bounded above (`u` bounded), `le_csSup`.
- `abs_maxDrop_sub_le`: `maxDrop=-u(b)` (`IsVoltage.center_le`), Theorem 1 at `z=b`, `log(1/ε)=-logε`.

## `Density`
`tendsto_ncard_lattice`: Mathlib `ZLattice.covolume.tendsto_card_div_pow''`-type theorems (number of points of a `ℤ`-lattice in `r·s` divided by `r^n`) with `s` the closed unit disc, volume `π`; covolume of `lattice d α` = `|d|²Im α` (`PeriodPair`, `ZLattice.covolume_eq_det_mul_measureReal`, Tau Ceti `Elliptic/Period/Covolume`, compiled). `IsParam`: `d²Im α=1`. Hexagonal: `BR⊇R` (`redLattice_subset`), `ncard(BR∩B)-ncard(R∩B)`, densities `3/2` and `1/2` (`d₃²√3/2=2/3`; `|√3d₃β|²√3/2=2`).

## `Main`
Corollaries. `wellPosed_*`: existence and `IsVoltage.eqOn`. `maxDrop_scale`: `IsVoltage.scale` with `r` and `r⁻¹` gives a bijection of the solutions; `region`; the set is multiplied by `r²`; `Real.sSup_smul_of_nonneg`.
- `lattice_invariant_iff`: `forall_mul_mem_lattice_iff` and `exists_sq_eq_iff`.
- `lemma1_*`: `zeta_first_eq`, `zeta_second_eq`; `triSide/2=1/(√2·3^{1/4})`.
- `theorem2_*`: `abs_maxDrop_sub_le`, `potential_center_*`. `(3.1)`: `ε⁴+ε⁸≤2ε³` for `ε<1`.
- `triangular_lt_square`: `C_Y-C_M>0.0131310`, and `(A_4(ε⁴+ε⁸)+A_6(ε⁶+ε¹²))/(2π)≤0.01227` at `ε=0.46` (increasing in `ε`). `23/50<1/2<triSide/2`.
- `square_lt_hexagonal`: `V^H-V^S≥C_M-C_H-errors`, `C_M-C_H=0.0420278`; at `ε=2/5` the errors are, with `hexCubicConst≤2.9`: `(1/2π)(0.69021·((0.4899)⁶+(0.4899)¹²)+(9/8)·2.9·0.064+1.506704·(0.0256+0.00065536))≤0.0411`. `maxDrop hexagonal≥-u(0)` for the solution `u`. `2/5<hexSide/2=0.43869`.
- `location_*`: `center_mem_region`, `maxDrop_eq`, `eq_center_iff`, `center_four`, `center_six`; for the square `z+b∈Λ ⟺ z-b∈Λ` as `2b∈Λ`.
- `claim_section6`: `z` in the closed triangle, `u(z)=u(b)` would give `z=±b+λ`; the only such point in the triangle is `b`: in the coordinates `z=(x+yα)d`, `x,y≥0`, `x+y≤1`, `b=(1/3,1/3)`; `(1/3+m,1/3+n)`: `m=n=0`; `(-1/3+m,-1/3+n)`: `m,n≥1`, sum `≥4/3>1`.
