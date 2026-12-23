# Referee 3: `Values`, `Bounds`, `Density`, `Hexagon`, `Main` (documents E, G, H)
Read: PDF pp. 533–536, 543–547 as images, the rest of the paper in `scratch/paper.txt`; all Lean files (A–D, F only as interfaces). Scripts: `scratch/rv3/{vals,sharp,full}.py`, `names.lean`, `vis.lean`, `vis2.lean` (elaborated with `scripts/lbuild --file`). `NOTEBOOK.md` does not exist yet, so its entries could not be checked; section 5 lists what I would expect there.

## 1. Verdicts
| Module | Verdict |
|---|---|
| `Values/Product` | statements correct; proof correct, the gluing before Liouville must be written out (m5) |
| `Values/HalfPeriod` | correct and complete |
| `Values/Gamma` | correct and complete |
| `Bounds` | correct and complete |
| `Density` | statements correct; the cited Mathlib theorem does not give the limit in real `R` (m4) |
| `Hexagon/Lattice` | correct and complete; coset computations verified |
| `Hexagon/Drop` | statements correct; the function defined in the document violates one clause of the statement (M3) |
| `Main` | every statement is true as written; the comparison of Section 3 is weaker than the paper (M1, M2) |

No blocker. Three majors, all with a concrete fix.

## 2. Major findings
**M1. `triangular_lt_square`, `square_lt_hexagonal`: range smaller than the claim of the paper.** The paper (p. 535) says: "even at the limits of the error bounds, the triangular arrangement outperforms the square and hexagonal arrangements **for all pad sizes**", and that the hexagonal one is the worst. The range 0.1–0.3 is only that of Figure 3 and of "industry norms". Lean has `ε ≤ 23/50` and `ε ≤ 2/5`. This covers the figure, not "all pad sizes" (disjoint pads: `ε < 1/2`, resp. `ε < hexSide/2 = 0.43869`).
With the bounds (4.31), (4.33) alone the claim is false near the end: the errors exceed `C_Y-C_M = 0.01313108` for `ε > 0.46726` (0.017667 at `1/2`). But the inequality is true on the whole range, and a small refinement proves it.
- *Square lattice.* Pair the points `±1, ±i` with `±1±i` (`λ⁴ = -4`): `(1-w)(1+w/4) = 1-(3w/4+w²/4)`, `w=z⁴`. With `x=3ε⁴/4+ε⁸/4`, the error of the square case is at most `(1/8π)[4x(1+x/2+x²/(3(1-x)))+(4A_4-5)ε⁴(1+ε⁴/16)]`. At `ε=1/2`, together with `A_6(ε⁶+ε¹²)/(2π)`, the total is `0.01214 < 0.01313`. So **`triangular_lt_square` holds for all `ε < 1/2`**.
- *Square against hexagonal.* With the same refinement, the factor `9/8` replaced by its true value `1+1/16+1/168 = 1.06845…` (from (4.26) with `|w| ≤ 1/8`), and `hexCubicConst ≤ 9/4` (true value 2.198826), the total at `hexSide/2` is `0.04108 < 0.04203`. So **`square_lt_hexagonal` holds for all `ε < hexSide/2`**. If `9/4` is hard, pair the 3 nearest points of `Λ-b` with the 3 at distance `2|b|` (cubes of opposite sign, ratio 8); then `hexCubicConst ≤ 2.6` is enough (total `0.0403`).
- Actual extrema of the boundary values (`sharp.py`) leave margins 0.0040 at `ε=0.4999` and 0.0201 at `hexSide/2`, so there is room.

*Fix*: state both for the full range. If this is not done, say in the docstrings, README and NOTEBOOK that the ranges are restricted and why.

**M2. The comparison triangular < hexagonal is missing, and so is the comparison with `V^H(ε) = -u(0)`.** The quoted sentence compares the triangular with *both* others, and the third curve of the paper is the drop at the centre of a hexagon, not `maxDrop hexagonalVertices`. The present error terms already give it on the full range: at `ε=hexSide/2`, with `hexCubicConst ≤ 2.9`, the errors are `0.04734 < C_Y-C_H = 0.05515890`.
*Fix*: add
```lean
theorem triangular_lt_hexagonal (hε : 0 < ε) (hε' : ε < hexSide / 2)
    (hu : IsVoltage hexagonalVertices ε u) : maxDrop triangularLattice ε < -u 0
```
and state `square_lt_hexagonal` also with `-u 0` on the right (stronger; `hexagonal_drop_le_maxDrop` gives the version with `maxDrop`).

**M3. `exists_hexagonal_function`, document H: the function defined there does not satisfy the statement.** H defines `v(z)=h(z/c)-h(z/κ)` for all `z ∉ R`. At a vertex `z ∈ P = BR\R`, `σ(z/c)=0` and Lean's `log 0 = 0` gives `h(z/c)=|z/c|²/4`. This is not periodic, so the clause `∀ z, ∀ l ∈ redLattice, v (z + l) = v z` fails: `v(d₃)=0.122`, `v(d₃+√3d₃β)=1.854`. The statement itself is true.
*Fix*: define `v = 0` on `hexagonalVertices`, `v = -log 3/(4π)` on `R`, and the formula off `BR`. Periodicity on the three sets then follows from `add_mem_hexagonalVertices_iff`, invariance of `R`, and `IsParam.potential_add`. (The other clauses do not see the values on `P`.)

## 3. Minor findings
- **m1. `areal_density`**: number of pads per unit area for the normalized lattices only. Not formalized: the proportion `p` for general sides (`πε²/d₁²`, `2πε²/(√3d₂²)`, `4πε²/(3√3d₃²)`), (2.2), and "each hexagon has area 2". `tendsto_ncard_lattice` already contains the first two; quote it in the docstring, or add a statement with general `d` and `d₂² = 2/√3 d₁²`.
- **m2. Negativity**: "the voltage between the pads will then be negative" (Section 2) is only `IsVoltage.nonpos` (`≤ 0`) and is not in `Main`. Add `u z < 0` for `z ∈ region P ε` (strong maximum principle, or say it is omitted).
- **m3. `hexConst`** is defined by the final closed form; its link with the paper's `|A|²/8-(2π)⁻¹log|σ_R(A)|` is only in the docstring. `sigma redLattice` is available, so add `hexConst = hexSide^2/8 - 1/(2π) * log ‖sigma redLattice hexSide‖` (from `sigma_mul_lattice`, `hexConst_eq`). Also put the printed value `|σ(A/(β√2))| ≃ 0.642836690101` in `Main`; it is proved only in `Numerics/Constants`.
- **m4. `tendsto_ncard_lattice`**: `ZLattice.covolume.tendsto_card_div_pow''` is a limit over `n : ℕ` and its limit is a volume in basis coordinates; the statement needs real `R`. Use `ZLattice.covolume.tendsto_card_le_div'` with `X = univ`, `F x = ‖x‖^2` (`finrank ℝ ℂ = 2`; limit in real `c`, then `c = R²`), limit `π/covolume`. The covolume is `PeriodPair.covolume_lattice : covolume L.lattice = |(conj ω₁ * ω₂).im|`, which is more direct than `covolume_eq_det_mul_measureReal`. It is **not visible** from `Density` (Legendre imports it privately; checked): add `import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume` (compiled).
- **m5. `sigma_add_mul_sigma_sub`**: the argument is right (signs, periodicity, `Q=-u⁻²+O(1)`, `G(v)=0` because `σ(0)=0`), but the gluing is left open, and the alternative "`σ²σ²G` is entire and bounded by `C|σ|²`" is not a proof without dividing again. Use the compiled `PeriodPair.IsEllipticFunction.exists_eventuallyEq_const` (Tau Ceti `Elliptic/Liouville`): `G` with its Lean values is periodic everywhere (at `Λ`, `Q=0`) and meromorphic; order `≥ 0` at `Λ` by boundedness; so `G = c` off a discrete set and `c = G(v) = 0` by continuity at `v`. It also needs an explicit import (checked: not visible through `Lattice.Pair`).
- **m6.** `Real.betaIntegral` does not exist. Use `ProbabilityTheory.beta` with `ProbabilityTheory.beta_eq_betaIntegralReal`, or `Complex.Gamma_mul_Gamma_eq_betaIntegral` with casts.
- **m7. `IsParam.arcConst_eq`**: `he : 0 < e` follows from `h2` and `exists_weierstrassP_half`; drop it or keep it knowingly. `hexagonal_drop_le_maxDrop` only needs `ε < hexSide`.
- **m8. README, "Not formalized"** should also list: the Brownian exit time interpretation, `Δu=c`, the three saddle points at the midpoints of the sides (p. 548, "we are going to prove"), and the presumption that the maximum in the hexagonal case is at the centre.
- **m9.** Formula (3.1): the error is in fact `O(ε⁴)`; `theorem2_square` shows it. Say so in the docstring.

## 4. Checks made
**Constants** (30 digits): `C_M=0.153418893205338`, `C_Y=0.166549975068418`, `hexConst=0.111391075030255`, `|σ(b_t)|=0.642836690101428`: all within `5·10⁻¹³` of the printed values. `A_4=1.50670300992`, `A_6=0.690209424534`, `hexCubicConst=2.198825958`. `hexConst=C_Y-log2/(4π)` exactly.

**Margins of document G**: at 23/50 errors `0.0122683 < 0.0131311` ✓; at 2/5 errors `0.0410671 < 0.0420278` ✓. Maximal ranges of the present proofs: 0.46726 and 0.40282 (0.42956 with the true `hexCubicConst`). Errors are increasing in `ε`, `23/50 < 1/2 < triSide/2`, `2/5 < hexSide/2` ✓.

**Document E**: duplication sign, `αb=b-1`, `α²b=b-d`, vanishing of `g₂`/`g₃`, `4e³=g₂e` / `4e³=g₃`, positivity of `e`, `s'²=e(1-s^q)`, and the limits at 0 (in Lean `℘(0)=0`, so `s(0)=√(e/0)=0` automatically) ✓. `arcConst 4 = 1.311028777`, `arcConst 6 = 1.214325324`, equal to both Gamma forms. `norm_sigma_center_square` (0.836472886) and `norm_sigma_center_triangular` (0.265645197) agree with the closed forms. The argument of `σ(b)` through the real function `σ(tb)/(tb)` is complete.

**Document H**: `(m+nα)d₃ ∈ R ⟺ 3 | m-n`, and `a/(√2β) ± b_t ∈ Λ`, checked for `|m|,|n| ≤ 6`; `√3β=1+α`, `hexSide=√(2/3)triSide`, `|b_t|=d₃/√2` ✓. `v(0)=-log3/(4π)` ✓ numerically. Expansion at `b_t` ✓ at three points. Explicit bound at `ε=0.2, 0.4, d₃/2`: actual boundary error 0.00174, 0.0146, 0.0196 against 0.0032, 0.0267, 0.0359 ✓. Signs of `K_ε`, `c_ε-d_ε` ✓. Density of the hexagonal arrangement: 1.0018 at `R=80`.

**Lean values**: `lemma2` rightly excludes `z ∈ Λ` in the periodicity; `lemma3` is true at `z=0` (`log 0=0`); `maxDrop_scale` is true for every `P` and `ε` (also when the set is empty or unbounded); `hexagonal_drop_isBigO` has the constant before `ε`, `u`. Casts in `sigma_centers`, `maxDrop_scale` elaborate as intended.

**Names**: exist: `weierstrassSigma_add_coe`, `derivWeierstrassP_sq`, `deriv_weierstrassP`, `weierstrassPExcept_add`, `differentiableOn_update_limUnder_of_bddAbove`, `Real.Gamma_mul_Gamma_add_half`, `Real.Gamma_mul_Gamma_one_sub`, `Real.sSup_smul_of_nonneg`, `IsGreatest.csSup_eq`, the covolume names. Compiled in Tau Ceti: `Elliptic/{Function, Liouville}`, `Weierstrass/{Sigma, Zeta, Legendre}`, `Period/{Pair, Map, Covolume}`, `PDE/Perron/Barrier`. Not compiled: `Weierstrass/{Addition, HalfPeriod, Product}`, as the document says for the first.

## 5. Completeness of `Main` with respect to the paper
| Paper | Where |
|---|---|
| (2.1) | `IsVoltage`, `wellPosed_lattice`, `wellPosed_hexagonal` |
| Section 2: scaling law | `maxDrop_scale` (`IsVoltage.scale`) |
| Section 2: negativity; densities, (2.2) | m2; `areal_density`, m1 |
| Section 2: Brownian motion, `Δu=c`, model; Table 1 | not formalized (m8) |
| (3.1), (3.2) | `maxDrop_square_isBigO`, `maxDrop_triangular_isBigO`, `theorem2_values` |
| (3.3) | `hexagonal_drop`, `hexagonal_drop_isBigO`, `hexagonal_value` |
| Section 3, abstract, Section 7: order of the arrangements | `triangular_lt_square`, `square_lt_hexagonal`: **partial, M1, M2** |
| `V_max^H ≥ V^H` | `hexagonal_drop_le_maxDrop` |
| (4.1)–(4.3), invariance | `lattice`, `IsParam`, `lattice_invariant_iff` (corrected: also `q=3`) |
| (4.4), (4.5) | `sigma`, `zeta` |
| (4.6), (4.7) | `sigma_add_first`, `sigma_add_second`, `legendre` (not in `Main`) |
| (4.8) | `quasiPeriodicity` |
| (4.9)–(4.14) | `Lattice/Basic`, `Sigma/Periodic` (`zeta_first`, `zeta_second`, `zeta_*_eq`) |
| Lemma 1, (4.15), (4.16) | `lemma1_square`, `lemma1_triangular` |
| (4.17) | `IsParam.sigma_add` (not in `Main`) |
| Lemma 2, (4.18), (4.19); (4.20) | `lemma2`; `sigma_pow_mul_conj` |
| Lemma 3, (4.21) | `lemma3` |
| (4.22), (4.23) | `lemma3_values`; the double sums in `latticeConst_four`, `latticeConst_six` |
| (4.24)–(4.26) | `Sigma/Local` |
| Theorem 1, (4.27)–(4.30) | `theorem1`, existence in `wellPosed_lattice` |
| Theorem 2, (4.31)–(4.34) | `theorem2_square`, `theorem2_triangular`, `theorem2_values` |
| (4.35), (4.36), Abramowitz–Stegun | `potential_center_*`, `sigma_centers` |
| Section 5: `v_BR`, `v_R`, `c_ε`, `d_ε`, expansion at `A` | `Hexagon/Drop`, `potential_center_add` |
| Section 5: 0.642836690101 | `Numerics/Constants` only (m3) |
| Section 6: square, triangle, Claim | `location_square`, `location_triangular`, `claim_section6` |
| Section 6: Hessian `1/2` at `p`; saddle points | `iteratedFDeriv_center`; not formalized (m8) |

**Theorems 1 and 2** are faithful. `ε < d/2` (disjoint pads) is the implicit hypothesis of the paper, and `Bounds` proves Theorem 1 under the weaker `ε^q ≤ 3/5`. The bounded solution is the right reading of "the solution".

**Errors of the paper, checked in the PDF (for NOTEBOOK)**
1. p. 535, "at the limits of the error bounds … for all pad sizes": not true of the bounds (4.31), (4.33) for `ε > 0.4673`.
2. p. 535: Theorem 2 is said to give bounds "in each configuration" and to imply (3.3); it does not treat the hexagonal one, and Section 5 has no explicit constant.
3. p. 537: invariance also for `q=3`. 
4. (4.22): 1.50670300 is truncated; rounded it is 1.50670301. Also p. 534: `d₂=1.07457`, printed 1.0745.
5. p. 543: `ε^p+ε^{2p}` should be `ε^q+ε^{2q}`; pp. 544–545: `h_s` should be `h_ε`.
6. p. 546: the estimate of `v_BR` "for all `z ∈ D(0,ε)`" holds only on `∂D(0,ε)` (there is a logarithmic pole at 0).
7. Section 5 uses `v(0)` without saying that the singularities at `R` cancel. Confirmed.
