# Referee 2: `Dirichlet/*`, `Location/*`, Sections 2 and 6 in `Main`

Checked against the PDF (pp. 547–550), the text and the TeX. Lean checks: `scratch/rv2/Check.lean`, `Check2.lean` (single files, no project build). Numerics: `scratch/rv2/num.py`.

## Verdicts

| Module | Statements | Written proof |
|---|---|---|
| `Defs`: `region`, `IsVoltage`, `maxDrop` | correct | – |
| `Dirichlet/Region` | correct | complete |
| `Dirichlet/Maximum` | correct | complete; note 1 on `scale` |
| `Dirichlet/Existence` | correct | complete; notes 4, 5 |
| `Dirichlet/Boundary` | correct | complete; one wrong Mathlib name (2) |
| `Location/Derivative` | correct | complete; one module not compiled (3) |
| `Location/Tile` | correct | complete; notes 6, 7 |
| `Location/Square` | correct | complete |
| `Location/Triangle` | correct | complete, every sign checked |
| `Location/Center` | correct | complete |
| `Main`: `wellPosed_*`, `maxDrop_scale`, `location_*`, `claim_section6` | correct | complete; note 1 |

**No blocker, no major.** The statements can be frozen. The findings are minor: they concern library names, helper lemmas and the wording of the notes on the paper.

## Findings (all minor)

1. **`IsVoltage.scale`, `maxDrop_scale` (proof).** `P` is arbitrary, so `region P ε` need not be open and `ContDiffOn` does not give `ContDiffAt`. `InnerProductSpace.laplacian_smul` needs `ContDiffAt` and cannot be used. The identity `Δ(r²u(·/r))(w)=(Δu)(w/r)` holds for every function `u`; I proved it in Lean (`Check.lean`). *Fix:* add to C and G: "use `TauCeti.laplacian_comp_smul_right` and `fderiv_const_smul_field` or `InnerProductSpace.laplacian_CLE_comp_left`, which need no regularity". The same remark holds for `comp_isometry`, which has no `LocFinite` hypothesis: `TauCeti.laplacian_comp_linearIsometryEquiv_right` and `TauCeti.laplacian_comp_add_right` are unconditional and compiled.
2. **`exists_harmonicAt_eventuallyEq` (library).** `harmonic_is_realOfHolomorphic` does not exist in the pinned Mathlib. *Fix:* `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` with `AnalyticAt.harmonicAt_re`. "Harmonic ∘ analytic is harmonic" then takes 8 lines: `X.comp_an` in `Check2.lean`, compiled. The toolkit has `ddbar_comp_of_analyticAt` (`AnalysisToolkit.Complex.Wirtinger.Laplacian`).
3. **`IsVoltage.laplacian_fderiv` (library).** Tau Ceti `Harmonic/Deriv` exists but is not compiled, and the document does not say so. *Fix:* use the local representation `f=Re F`, `∂_v f=Re(F'v)`: `X.fderiv_harm` in `Check2.lean`, compiled.
4. **`LocFinite.exists_harmonicOnNhd` (library).** `TauCeti.dist_lt_dist_pointReflection` exists, but its module `Analysis/Convex/PointReflection` is not compiled. *Fix:* give the triangle inequality: `|x-y|≥2(ε+n)-|x-a|≥ε+n=|ξ-y|`, equality only for `x=ξ`. `exists_norm_eq_restrict_eq_of_closed` is a deprecated alias of `exists_norm_eq_domRestrict_eq_of_closed`.
5. **`LocFinite.exists_harmonicOnNhd` (proof).** If `region P ε` is empty (large `ε`), its frontier is empty and `C` may be negative, so the extension with `|G|≤C` does not exist. *Fix:* "if `Ω=∅` there is nothing to prove; otherwise `∂Ω≠∅` and `C≥0`". The sentence "Boundary data `g_n`: … `=g` on `∂Ω∩B(a,ε+n/2)`…: to have a simple choice" should be deleted up to "extend first".
6. **`IsParam.lt_norm_sub_of_mem_tile`.** The proof gives a statement without `ε`. *Proposal:* `d / 2 ≤ ‖z - l‖`, without `hεd` (name `half_le_norm_sub_of_mem_tile`).
7. **Missing shared helpers.** The invariance of `region` under the symmetries, and the resulting identities for derivatives (`u_x(z̄)=u_x(z)`, `u_x(d-z̄)=-u_x(z)`, …), are used in `Tile`, `Square`, `Triangle`, `Center`, `Bounds` and `Hexagon`, but no statement provides them; parallel implementers will write them several times. *Fix:* add
   - in `Region`: `mem_region_isometry_iff (T : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (hT : ∀ z, T z + c ∈ P ↔ z ∈ P) : T z + c ∈ region P ε ↔ z ∈ region P ε`;
   - in `Maximum`: `IsVoltage.fderiv_isometry` (hypotheses of `apply_isometry`, `z ∈ region P ε`): `fderiv ℝ u (T z + c) (T v) = fderiv ℝ u z v`.
8. **`exists_tendsto_fderiv`.** `hsep` has the form `b ≠ a → 2ε < ‖b - a‖`; everywhere else it is `a ≠ b → 2ε < ‖a - b‖`. Use one form.
9. **`not_isLocalMin_of_laplacian_neg` (proof).** Name the tool: `isLocalMax_of_deriv_deriv_neg`. With a local minimum the restriction is locally constant, so its second derivative is `0`, a contradiction.
10. **NOTEBOOK, first gap of Section 6.** The omission is real but closes in one line, and the note should say so. See "The gaps of the paper".
11. **README, "Not formalized".** The paper announces "three saddle points at the midpoints of the sides" (p. 548). It is not part of the Claim, is not proved separately in the paper, and is not in `Main`. *Fix:* add it to the list.
12. **`claim_section6` (docstring).** In the paper `u` solves the mixed problem in the triangle (`∂u/∂n=0` on the sides). The Lean statement is about the restriction of the solution in `Ω_ε`; the paper makes this identification without comment. *Fix:* one sentence in the docstring.
13. **README** refers to `NOTEBOOK.md`, which does not exist yet.

## The particular points

**`maxDrop_scale` for every `P` and `ε`: true.** `w↦w/r` is a homeomorphism, so region, closure and frontier correspond for any set `P`, also for `ε≤0` (`closedBall` empty or a point, as `rε` has the sign of `ε`). By finding 1 the Laplacian condition corresponds without regularity. With `r` and `r⁻¹` the set in `maxDrop` is multiplied exactly by `r²`, and `Real.sSup_smul_of_nonneg` has no hypothesis on the set. So the empty and the unbounded case (`sSup=0`) are covered.

**`wellPosed_*` for every `ε>0`: true**, also for overlapping pads and empty region. At a corner of overlapping pads one pad gives the exterior disc; no connectedness is needed in the Tau Ceti theorem. Boundedness is needed for uniqueness, as the document says.

**Maximum principle: correct.** `frontier(Ω∩B)⊆(∂Ω∩closure B)∪(closure Ω∩∂B)`, `ℓ≥0` on the closure; `C²` with `Δ≥0` gives `SubharmonicOn` by `ContDiffOn.subharmonicOn_of_laplacian_nonneg` (compiled). `SubharmonicOn.le_of_le_frontier` is simpler than the cited variant. Theorem 1 (Section 4.6) uses `abs_sub_le` correctly; replacing the cell argument of the paper is justified.

**Perron: correct.** Both barriers are right. On `|z-a|=ε+n` a point of `closure Ω` is in `D_m`, or in `∂Ω` where the difference is `0`; so `|f_m-f_n|≤2Cℓ/L_n`.

**Schwarz reflection: correct.** `-w(z₀e^{-ζ̄})` is the reflection `z↦ε²/z̄`; discs centred on `Re ζ=0` are invariant under `ζ↦-ζ̄`. The converse mean value theorem asks for arbitrarily small radii only. In `exists_tendsto_fderiv` the sign `g≤0` and the factor `1/ε²` are right.

**`fderiv_nonneg_of_forall_not_isMinOn`: true and usable.** Continuity of the extension is `continuousOn_extendFrom` with `A=Ω`, `B=K⊆closure Ω`. `g≤0` and `harc` give nonnegative limits on the arcs. `hmin` has the form that both cases deliver (`f+δp` on `K∩Ω`, `δ→0⁺`).

**Square.** Correct. For `K=[0,1/2]²` the lemma for the tile does not apply (the tile is half of `K`), but the direct bound in the document (`≥1/2`) is right.

**Triangle, first step.** I recomputed everything.
- Cases: `x=d/2` (contains the corners `d/2` and `b`), `y=0`, interior, open median; `x=0` forces `z=0∉Ω`. They are exhaustive.
- Median: `n=-it=(1/2,-√3/2)` points into `T`; the reflection `z↦αz̄` fixes `t` and changes the sign of `n`, so `H(t,n)=0`. `∂_t f=-(√3/2)H(t,t)-δy=0`, and one-sided `∂_n f=-(1/2)H(n,n)+√3δy≥0`. With `H(t,t)+H(n,n)=1` this gives `2δy/√3≥1/2`.
- `y≤d/(2√3)`, so `δd<1/4` is more than enough (`δd<3/2` suffices).
- Near the arc: a minimum in `K∩Ω` is in the open set `Ω`, so `z±st`, `z+sn` are admissible for small `s`; the arc itself is treated by the general principle. Near `b`: `z=b` has `x=d/2`.

**Triangle, median and second step.** Correct: `u_x=(√3/2)u_t`; `p=d²-(x-d/2)²≥3d²/4`; reflection in `x=d/2`. The remark that the first step works for the square lattice is also right (`H(n,n)≤2δy` against `H(n,n)=1+2δy`).

**`Center`.** Correct, including strictness (`H(i,i)=1/2` against a constant segment ending at `b`) and the equality case.

**`exists_mem_tile`: correct and usable.** `β : Type` is enough: the functions used have values in `ℝ` and `Prop`, both in `Type`. There is no universe problem, because the quantifier is inside a proposition. I checked the application with `β=Prop` in Lean. The docstring should say that "every invariant function has the same value" expresses equivalence under the symmetry group.

**Numerics.** Triangular lattice, `ε=0.02,…,0.535` (`d/2=0.537`), and square lattice, `ε=0.02,…,0.49`: `u_x≤0`, `u_y≤0` on `T` up to rounding and truncation (at most `2·10⁻⁷`), minimum of `u` on the sampled tile at `b`, `H(b)=0.50000`.

## The gaps of the paper (checked independently, pp. 549–550)

1. *Sides of the last region.* **Real omission, easy to repair.** `∂Ω_t` contains the pieces of the sides from the midpoints to `v₁`; the sign of `u_{d₁}` there is not discussed. Repair: `u_{o₁}≥0` in the yellow region and `u_{o₁}=0` on the side give `u_{o₁o₁}≤0` there, so the second derivative along the side is `≥1`; it starts from `0` at the midpoint, so the derivative towards `v₁` is positive. (Numerically the second derivative is `≥1` for all radii tested.)
2. *Continuity in `t`.* **Real omission.** "By continuity" and the exclusion of `t*<t₀` need `C¹` dependence on `t` up to the circles, and `C²` near `p`. This is standard, but not proved.
3. *Start for small `t`.* **Real omission.** "One can check" needs `C¹` closeness of `u^t` and `v` up to the shrinking circles. The critical points of `v` are cited from Lin–Wang, which is a legitimate citation and not a gap.

The Claim is true and the strategy of the paper can be completed. I recommend "details not given" instead of "gaps" in README and D. The replacement by the direct proof is justified: it avoids 2, 3 and the citation, and it keeps the second half of the argument of the paper.

## Library names

Exist, compiled, and say what is claimed: `SubharmonicOn.le_of_le_frontier_of_subharmonicOn_neg` (available through `Perron.Barrier`), `le_of_laplacian_nonneg_le_frontier` (`Laplacian/WeakMaximumPrinciple`), `isBarrier_log_norm_sub`, `exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier`, `harmonicOnNhd_of_tendstoLocallyUniformlyOn`, `harmonicOnNhd_of_setAverage_ball_eq`, `Harmonic/Isometry` (all Tau Ceti); `HarmonicAt.analyticAt` (root namespace), `LocallyFinite.isClosed_iUnion`, `continuousOn_extendFrom`, `Real.sSup_smul_of_nonneg` (Mathlib).
Exist, not compiled: `harmonicOnNhd_ite_neg_comp_hyperplaneReflection` (the document says so), `Harmonic/Deriv`, `dist_lt_dist_pointReflection`.
Does not exist: `harmonic_is_realOfHolomorphic`.
