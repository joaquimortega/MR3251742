# H. `Hexagon/{Lattice, Drop}`
Paper: Section 5, (3.3). `Λ` triangular lattice of (4.3), `d₂=triSide`, `d₃=hexSide=√(2/3)d₂`, `β=e^{πi/6}`, `BR=√(2/3)Λ`, `R=√2βΛ`, `P=BR\R`, `A=d₃`.

## `Lattice`
- `hexSide=√(2/3)·triSide`: `4/√27=(2/3)(2/√3)`. `√3d₃=√2d₂`. So `mem_blackRed_iff`, `mem_redLattice_iff` with `mul_mem_lattice_mul_iff`. (`1/√(2/3)=√(3/2)`.)
- `redLattice_subset`: `√3β=1+α` (`(3+i√3)/2`), so the generators of `R` are `(1+α)d₃`, `α(1+α)d₃=(α+α²)d₃=(2α-1)d₃`.
- In coordinates: `(m+nα)d₃∈R ⟺ m-n≡0 mod 3`: `(1+α)(m'+n'α)=(m'-n')+(m'+2n')α`. So `d₃∉R`.
- `center_mem_of_mem_hexagonalVertices`: `a=(m+nα)d₃`, `m-n≡±1 mod 3`. `d₃/(√2β)=d₂/(√3β)=d₂/(1+α)`, `b_t=αd₂/(1+α)`; `d₂/(1+α)=d₂-b_t`. So `a/(√2β)=(m+nα)(d₂-b_t)≡-(m+nα)b_t`; `αb_t≡-b_t`: `≡(n-m)b_t mod Λ`, `3b_t∈Λ`.
- `locFinite_hexagonalVertices`: subset of a scaled `Λ`. `hexSide_le_norm_sub`, `hexSide_le_norm`: differences of points of `BR`, `le_norm`.
- `hexCubicConst_eq`: `λ=√2βλ'`, `A=√2β(d₂-b_t)`; `|λ-A|=√2|λ'+b_t-d₂|`; the map `λ'↦d₂-λ'` permutes `Λ`: `|λ''-b_t|`.

## `Drop`
- **`exists_hexagonal_function`**. `c=√(2/3)`, `κ=√2β`. With `σ(w)=w s(w)` (`exists_sigma_eq_mul`): for `z∉BR`, `h(z/c)-h(z/κ)=(3/8-1/8)|z|²-(1/2π)log|σ(z/c)/σ(z/κ)|` and `|σ(z/c)/σ(z/κ)|=√3|s(z/c)/s(z/κ)|` (`(1/c)/(1/√2)=√3`). Near `0` the right side is smooth. Definition: `v(z)=h(z/c)-h(z/κ)` for `z∉BR`, `v=-log3/(4π)` on `R`, `v=0` on `hexagonalVertices` (in Lean the formula has a value there, because `log 0=0`, and it is not periodic). Periodicity on the three sets: `add_mem_hexagonalVertices_iff`, `R+l=R`, `IsParam.potential_add`. For `z∉BR`: `C²`, `Δv=(3/2)·1-(1/2)·1=1` (`Δ(h(z/c))=c^{-2}(Δh)(z/c)`). Near `0`: `v(z)=|z|²/4-(1/2π)(½log3+log|s(z/c)|-log|s(z/κ)|)` for all `z` near `0` (also `z=0`), harmonic up to `|z|²/4`. Near `l∈R` by periodicity: `z↦z+l` changes `z/c` by a point of `Λ` (`R⊆BR`) and `z/κ` by a point of `Λ`. NOTEBOOK: the paper does not say that the singularities of `v_{BR}` and `v_R` at the points of `R` cancel, although it uses `v(0)`.
  Bounded: `v` is periodic with respect to `R` and continuous on the compact set `{|z|≤√3d₃, dist(z,P)≥ε}`, every point is at distance `≤√3d₃` from `R`.
- `exists_isVoltage_hexagonal`: `LocFinite.exists_isVoltage`.
- **`abs_hexagonal_function_sub_le`** (the choice of `c_ε`, `d_ε` in the paper). `z=a+ζ`, `|ζ|=ε`. First term: `a/c∈Λ`, `h(z/c)=h(ζ/c)=-(1/2π)log|σ(ζ/c)|+(3/8)ε²`, and Lemma 3 with `|ζ/c|=√(3/2)ε<triSide/2` (`IsParam.pow_le`): `=(1/2π)log(1/(√(3/2)ε))+(3/8)ε²+E₁`, `|E₁|≤(A_6/2π)((ε/c)⁶+(ε/c)¹²)`. Second term: `a/κ=±b_t+λ`, `h` even and periodic: `h(z/κ)=h(b_t±ζ/κ)=C_Y+ε²/8+E₂` with `|ζ/κ|=ε/√2<d₃/(2√2)=|b_t|/2` (`|b_t|=d₂/√3=d₃/√2`), `|E₂|≤M/2π` by hypothesis.
- **`abs_hexagonal_sub_le_of_forall`**: `IsVoltage.abs_sub_le` with `v+K`-shift: `w=v-K_ε`, `K_ε=(1/2π)log(1/(√(3/2)ε))+ε²/4-C_Y`, `Δw=1`, `|w|≤err` on `∂Ω`. The points of `∂Ω` are not in `BR` (`|z-a|=ε<d₃/2`). `0∈Ω`. `-u(0)=-v(0)+K_ε±err`, `-v(0)=log3/(4π)`, and `log3/(4π)-(1/4π)log(3/2)=log2/(4π)`, `C_Y-log2/(4π)=hexConst` (`hexConst_eq`).
- `abs_hexagonal_sub_le`: `M=(9/8)hexCubicConst ε³` (`abs_potential_center_add_sub_le` with `|ζ|=ε/√2`, and `hexCubicConst_eq`). `abs_hexagonal_sub_le_sharp`: the same with `abs_potential_center_add_sub_le_sharp`; `|ζ|³/|b|³=ε³/d₃³` as `|b|=d₃/√2`.
- `hexConst_eq_sigma`: `redLattice=lattice(κd₂)α`, `A=d₃=κ(d₂-b)`, so `σ_R(A)=κσ_Λ(d₂-b)` (`sigma_mul_lattice`), `|σ_Λ(d₂-b)|=|σ_Λ(b)|` (`norm_sigma_add`: `|d₂-b|=|b|`), `d₃²/8=1/(6√3)=|b|²/4`, `log√2/(2π)=log2/(4π)`; `potential_center_triangular`, `hexConst_eq`.

The paper has `O(ε³)` without a value of the constant; the explicit constant makes possible the comparison `V^S_max<V^H`.

## Implementation notes
- `Δv = 1` at the points of `R` is obtained by continuity of `Δv` from the points near them, which are not in `BR`, instead of computing the Laplacian of the formula valid near `0` and translating it; the smoothness is proved as written.
- In the boundedness, the distance to `R` is bounded by `√2 d₂ = √3 d₃`.
- Some facts on the lattices are public lemmas of `Lattice/Basic` (`hexSide_eq`, `triSide_sq`, `hexSide_sq`) and of `Hexagon/Lattice` (`sqrt_three_mul_exp_pi_div_six`, `norm_center_eq`).
