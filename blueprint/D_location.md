# D. `Location/{Derivative, Tile, Square, Triangle, Center}`
Paper: Section 6. Coordinates: a pad at `0`; `b=center q d`; `T=tile q d` = triangle with vertices `0`, `d/2`, `b` (angles `π/q` at `0`, `π/2` at `d/2`). `u=u_ε`, `0<ε<d/2`, `Ω=region Λ ε`. `u_x=fderiv ℝ u z 1`, `u_y=fderiv ℝ u z I`.

## `Derivative`
- `contDiffAt`: `u-|z|²/4` is harmonic in the open set `Ω`, so analytic (Mathlib `HarmonicAt.analyticAt`). `laplacian_fderiv`: `Δ` commutes with directional derivatives (`Δ(∂_v w)=∂_v Δw`, `Δu=1` in the open set `Ω`); apply to `w=u-|z|²/4`, whose derivative differs by a linear function, the local representation `w=Re F`, `∂_v w=Re(F'v)`: compiled proof `X.fderiv_harm` in `/data/lean/papers-lean/MR3251742/scratch/rv2/Check2.lean`. (Tau Ceti `Harmonic/Deriv` has the statement but is not compiled.)
- `not_isLocalMin_of_laplacian_neg`: `Δf=∂₁²f+∂_i²f<0`, so one of the second derivatives is `<0`, and the restriction of `f` to that line has no local minimum: by `isLocalMax_of_deriv_deriv_neg` it has a local maximum, so with a local minimum it would be locally constant, with second derivative `0`.
- `IsVoltage.neg`: `u≤0` (`nonpos`); if `u(z)=0` at `z∈Ω` then `-u` has a local minimum at `z` and `Δ(-u)=-1<0`: contradiction with `not_isLocalMin_of_laplacian_neg`.
- **`fderiv_nonneg_of_forall_not_isMinOn`**. `K⊆closure Ω` (`mem_closure_region`). Let `F=fderiv u · v` on `Ω`, and at `z∈K` with `|z-a|=ε` let `F(z)` be the limit of `exists_tendsto_fderiv`, `g⟨z-a,v⟩≥0` by `harc` and `g≤0`. `F` is continuous on `K`: as a function on `closure Ω∩K` (`continuousOn_extendFrom`, or directly with sequences). If `F(z₀)<0` for a `z₀∈K∩Ω`, choose `δ>0` small with `F(z₀)+δp(z₀)<0` and `hmin`. `F+δp` has a minimum on the compact `K`, negative, at a `z₁`; `z₁∉∂Ω` since there `F+δp≥0`; so `z₁∈K∩Ω` is a minimum on `K∩Ω` with negative value: contradiction.

## `Tile`
- `isCompact_tile`: closed, `0≤x≤d/2`, `0≤y≤tan(π/q)d/2`.
- `half_le_norm_sub_of_mem_tile`: for `z∈T`, `l≠0`: `|z-l|≥d/2`. Explicit: `l=(m+nα)d`. It is enough `|z-l|≥|z|` and `|z-l|≥d/2`; `|z|+|z-l|≥|l|≥d` and `|z-l|≥|z|` give it. `|z-l|≥|z| ⟺ |l|²≥2⟨l,z⟩`, linear in `z`, so check the vertices `0`, `d/2`, `b`: `|l|²≥d Re l` (`|l|≥d`) and `|l|²≥2⟨l,b⟩`: for `q=4`, `m²+n²≥m+n`; for `q=6`, `m²+mn+n²≥m+n`.
- `exists_mem_tile`. Take `l` a nearest lattice point to `z` (`finite_inter_closedBall`), `w=z-l`: `|w|≤|w-l'|` for all `l'∈Λ`. Rotate by `α^k` and conjugate, so that `arg∈[0,π/q]`: write `w=|w|e^{iθ}`, `θ=2πk/q+θ'`, `|θ'|≤π/q`, `w'=α^{-k}w`, and `z'=w'` or `conj w'`. All these operations preserve the property `|w|≤|w-l'|`. With `l'=d`: `Re z'≤d/2`; `arg z'∈[0,π/q]` gives `0≤y≤x tan(π/q)`. The function `f` is invariant in each step. (`f(z-l)=f(z)`: from the hypothesis at `w=z-l`.) Second part: if `z'=b`, then `conj b=α^{-1}b`, so `w=α^jb` for some `j`, and `z∈α^jb+Λ`. `αb-b∈Λ` for `q=4` (`ib_s=b_s-1`) and `αb+b∈Λ` for `q=6` (`αb_t+b_t=αd`): so `α^jb∈±b+Λ`.
- `two_mul_lt_norm_sub`: `le_norm` for `a-b`.
- `add_lattice`, `mul_param`, `conj_param`: `IsVoltage.apply_isometry` with `T=id`, `T=`multiplication by `α` (`rotation`), `T=conjLIE`.

## `Square` (the first proof of Section 6)
The paper: `v_y` is harmonic, `0` on the lines of symmetry, and has a sign on the arcs. With the coordinates used here: `-u_x≥0` on `K={0≤x≤1/2, 0≤y≤1/2, |z|≥ε}`.
`fderiv_nonneg_of_forall_not_isMinOn` with `v=-1`, `p=1-x²≥0`. Arcs: the only centre at distance `ε` of a point of `K` is `0` (the others are at distance `≥1/2`), `⟨z,-1⟩=-x≤0`. `hmin`: let `z∈K∩Ω` be a minimum on `K∩Ω` of `f=-u_x+δ(1-x²)` with negative value, `δ>0`.
  - `x=0`: `u(-z̄)=u(z)`, so `u_x=0` and `f=δ>0`. `x=1/2`: `u(1-z̄)=u(z)`, `u_x=0`, `f=3δ/4>0`.
  - `0<x<1/2`: `f(z̄)=f(z)` and `f(z̄+i)=f(z)` (`u` has these symmetries, `p` does not depend on `y`). So `z` is a local minimum of `f` in a neighbourhood in `Ω`: points `w` near `z` with `Im w<0` or `Im w>1/2` are reflected into `K` (this is only needed if `y=0` or `y=1/2`). But `Δf=-2δ<0`: `not_isLocalMin_of_laplacian_neg`.
`fderiv_I_nonpos_square`: `u(i z̄)=u(z)` (reflection in the diagonal, `mul_param`, `conj_param`): `u_y(z)=u_x(i z̄)`.

## `Triangle`
The paper shows by continuation in the radius `t` that the derivative of `u^t` along the medians, in the direction of the vertices, is positive, and deduces that `u_{o₁}≥0` in the region bounded by two medians. NOTEBOOK: some details are not given in the first part. (a) The sign of `u_{d₁}` on the pieces of the sides that bound the last region is not considered; it follows in one line: `u_{o₁}≥0` in the region and `u_{o₁}=0` on the side, so `u_{o₁o₁}≤0` and the second derivative along the side is `≥1`, and the derivative is `0` at the midpoint. (b) The continuity in `t`, in `C¹` up to the circles, is standard but not proved. (c) The start for small `t` ("One can check") is not proved, and uses the critical points of the Green function (Lin–Wang). The following proof is for each `ε` and needs none of this. The symmetries of the derivatives are `IsVoltage.fderiv_isometry`.

**First step** (`fderiv_one_nonpos_triangular`): `-u_x≥0` on `T∩Ω`. `K=T∩{|z|≥ε}`, `v=-1`, `p=d²-y²`. On the arc (centre `0` only, `half_le_norm_sub_of_mem_tile`) `⟨z,-1⟩=-x≤0`. Let `z=x+iy∈K∩Ω` be a minimum on `K∩Ω` of `f=-u_x+δp` with negative value; `z≠0`.
  - `x=d/2`: `u(d-z̄)=u(z)` gives `u_x=0`, `f=δ(d²-y²)>0`.
  - `x<d/2`, `0≤y<x tan(π/6)`: `f(z̄)=f(z)`; so `z` is a local minimum also if `y=0`, but `Δf=-2δ<0`.
  - `x<d/2`, `y=x tan(π/6)>0` (the median). Let `t=e^{iπ/6}=(√3/2,1/2)`, `n=-it=(1/2,-√3/2)`, orthonormal; `n` points into `T`. The reflection `z↦αz̄` fixes the line `ℝt`, sends `n` to `-n`, and `u(αz̄)=u(z)`: on the line `u_n=0`, so `u_{tn}=0`. `-1=-(√3/2)t-(1/2)n`. Let `H` be the second derivative of `u` at `z`; `H(t,n)=0`, `H(t,t)+H(n,n)=Δu=1`. `f` has along the line a local minimum at `z` (interior point of the segment; `Ω` open): `0=∂_tf=-(√3/2)H(t,t)-δy`, as `∂_t(y²)=2y·(1/2)`. In the direction `n`, `z+sn∈T∩Ω` for small `s≥0`: `0≤∂_nf=-(1/2)H(n,n)+√3δy`, as `∂_n(-y²)=-2y·(-√3/2)`. From the first, `H(t,t)=-(2/√3)δy`, `H(n,n)=1+(2/√3)δy`. So `0≤-1/2+δy(√3-1/√3)`, false for `δ d<1/4` (`y≤d/2`).

**The derivative along the median** (`fderiv_center_nonpos_triangular`): at `z=sb` (`0≤s≤1`) the gradient is a multiple of `t`, `u_x=(√3/2)u_t`, so `u_t=(2/√3)u_x≤0`, and `b=|b|t`. (`s=0` is not in `Ω`, `sb∈T`.) This is the statement `u_{d_j}≥0` of the paper.

**Second step** (`fderiv_I_nonpos_triangular`), as in the paper: `-u_y≥0` on `T∩Ω`; `-u_y` is `u_{o₁}` for the median with foot `d/2`, and `T` is half of the yellow region. `v=-I`, `p=d²-(x-d/2)²`. Arc: `⟨z,-i⟩=-y≤0`. For a minimum `z` of `f=-u_y+δp` with negative value:
  - `y=0`: `u(z̄)=u(z)` gives `u_y=0`, `f>0`.
  - median: `-u_y=-(1/2)u_t≥0`, `f>0`.
  - `0<y<x tan(π/6)`, `x≤d/2`: `f(d-z̄)=f(z)`, so `z` is a local minimum also if `x=d/2`; `Δf=-2δ<0`.
The first step works for the square lattice too (`t=e^{iπ/4}`): remark for the notebook.

## `Center`
- `center_mem_region`: `half_le_norm_sub_of_mem_tile`, `|b|≥d/2>ε`.
- `iteratedFDeriv_center`. `H` = second derivative of `u` at `b`. Symmetry: rotation about `b` by `ρ`, `ρ=i` (`q=4`) or `ρ=e^{2πi/3}` (`q=6`): `u(b+ρζ)=u(b+ζ)`, because `ρb-b∈Λ` and `u` is invariant under multiplication by `ρ=α` or `α²` and under `Λ`. So `H(ρv,ρv)=H(v,v)`. A quadratic form `H(v,v)=A|v|²+Re(Bv²)` with `Re(Bρ²v²)=Re(Bv²)` for all `v`, `ρ²≠1`, has `B=0`; the trace is `2A=1`.
- **`center_lt`**. `z=x+iy∈T∩Ω`. Horizontal segment from `z` to `z₁=d/2+iy`: it is in `T` and in `Ω` (the distance to `0` increases, `half_le_norm_sub_of_mem_tile` for the others), `u_x≤0` (`Square` with `T⊆[0,1/2]²`, or `Triangle`), so `u(z₁)≤u(z)`. Vertical segment from `z₁` to `b`: in `T∩Ω`, `u_y≤0`, `u(b)≤u(z₁)`. Strict: suppose `u(z)=u(b)`; then `u` is constant on both segments. If `z₁≠b`, `u` is constant on a segment with end `b`, parallel to `i`: the second derivative of `s↦u(b-is)` at `0⁺` is `0`, against `H(i,i)=1/2`. If `z₁=b` and `z≠b`: `y=Im b` and `z∈T` force `x≥d/2`, so `z=b`, contradiction.
- `center_le`, `eq_center_iff`: `exists_mem_tile` with `f=` indicator of `Ω` times `u` (invariant everywhere) and `f=` indicator of `Ω`: `z'∈T∩Ω`, `u(z')=u(z)`. If `u(z)=u(b)`, then `z'=b` by `center_lt`, and the second part of `exists_mem_tile`. Converse: `u(b+λ)=u(b)`, `u(-b+λ)=u(-b)=u(b)` (`-1=α^{q/2}`).
