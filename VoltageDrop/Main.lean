/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Density
public import VoltageDrop.Hexagon.Drop
public import VoltageDrop.Numerics.Constants
public import VoltageDrop.Numerics.LatticeSums

/-!
# The theorems of the paper

T. Carroll, J. Ortega-Cerdà, *The maximum voltage drop in an on-chip power distribution network:
analysis of square, triangular and hexagonal power pad arrangements*, European J. Appl. Math. **25**
(2014), 531–551 (MR3251742). The definitions are in `VoltageDrop/Defs.lean`. No result of the
literature is assumed.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate
open Asymptotics
open scoped Pointwise

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d ε : ℝ} {α : ℂ} {u : ℂ → ℝ}

/-! ## Estimates of the errors for the comparisons -/

/-- `1 / 2 < d₂ / 2`. -/
private lemma half_lt_triSide_half : 1 / 2 < triSide / 2 := by
  have h3 : √3 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have h : (1 : ℝ) ^ 2 < triSide ^ 2 := by
    rw [triSide_sq, lt_div_iff₀ (by positivity)]
    linarith
  have := lt_of_pow_lt_pow_left₀ 2 IsParam.triangular.pos.le h
  linarith

/-- `ε² ≤ 1 / (3√3)` for the pads of the hexagonal arrangement. -/
private lemma sq_le_of_lt_hexSide_half (hε : 0 < ε) (hε' : ε < hexSide / 2) :
    ε ^ 2 ≤ 1 / (3 * √3) := by
  refine (pow_le_pow_left₀ hε.le hε'.le 2).trans_eq ?_
  rw [div_pow, hexSide_sq]
  ring

/-- `d₃ / 2 < 1 / 2`. -/
private lemma hexSide_half_lt : hexSide / 2 < 1 / 2 := by
  have h3 : (3 / 2 : ℝ) ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
  have h : hexSide ^ 2 < 1 ^ 2 := by
    rw [hexSide_sq, div_lt_iff₀ (by positivity)]
    linarith
  have := lt_of_pow_lt_pow_left₀ 2 zero_le_one h
  linarith

/-- From an inequality for the errors multiplied by `2π`. -/
private lemma lt_of_lt_two_pi_mul {E B C : ℝ} (hE : E < 6.28 * B) (hC : B ≤ C) (hB : 0 ≤ B) :
    E / (2 * π) < C := by
  have hpi := Real.pi_gt_d2
  rw [div_lt_iff₀ (by positivity)]
  calc E < 6.28 * B := hE
    _ ≤ C * (2 * π) := by nlinarith

/-- The error of the square arrangement is increasing in `ε`. -/
private lemma error_square_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (3 / 4 * x + 1 / 4 * x ^ 2) * (1 + (3 / 4 * x + 1 / 4 * x ^ 2)) +
        (latticeConst 4 squareLattice - 5 / 4) * (x * (1 + x / 16)) ≤
      (3 / 4 * y + 1 / 4 * y ^ 2) * (1 + (3 / 4 * y + 1 / 4 * y ^ 2)) +
        0.25670301 * (y * (1 + y / 16)) := by
  have hA := latticeConst_four_mem
  have : 0 ≤ latticeConst 4 squareLattice - 5 / 4 := by
    have := hA.1; norm_num at this ⊢; linarith
  have h2 : latticeConst 4 squareLattice - 5 / 4 ≤ 0.25670301 := by
    have := hA.2; norm_num at this ⊢; linarith
  have hy : 0 ≤ y := hx.trans hxy
  gcongr

/-- The error of Theorem 1 in the triangular arrangement is increasing in `ε`. -/
private lemma error_triangular_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    latticeConst 6 triangularLattice * (x + x ^ 2) ≤ 0.690209425 * (y + y ^ 2) := by
  have hA : latticeConst 6 triangularLattice ≤ 0.690209425 := by
    have := (abs_lt.1 abs_latticeConst_six_sub_lt).2
    norm_num at this ⊢; linarith
  have : 0 ≤ y := hx.trans hxy
  gcongr

/-- The sum of the errors in the comparison of the triangular and the square arrangements. -/
private lemma error_triangular_square (hε : 0 < ε) (hε' : ε < 1 / 2) :
    latticeConst 6 triangularLattice * (ε ^ 6 + ε ^ 12) +
      ((3 / 4 * ε ^ 4 + 1 / 4 * ε ^ 8) * (1 + (3 / 4 * ε ^ 4 + 1 / 4 * ε ^ 8)) +
        (latticeConst 4 squareLattice - 5 / 4) * (ε ^ 4 * (1 + ε ^ 4 / 16))) <
      6.28 * 0.0131 := by
  have h4 : ε ^ 4 ≤ (1 / 2) ^ 4 := by gcongr
  have h6 : ε ^ 6 ≤ (1 / 2) ^ 6 := by gcongr
  have hT := error_triangular_le (pow_nonneg hε.le 6) h6
  have hS := error_square_le (pow_nonneg hε.le 4) h4
  rw [← pow_mul, ← pow_mul] at hT
  rw [← pow_mul] at hS
  refine (add_le_add hT hS).trans_lt ?_
  norm_num

/-- The sum of the errors in the comparison of the triangular and the hexagonal arrangements. -/
private lemma error_triangular_hexagonal (hε : 0 < ε) (hε' : ε < hexSide / 2) :
    latticeConst 6 triangularLattice * (ε ^ 6 + ε ^ 12) +
      (latticeConst 6 triangularLattice * ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) +
        9 / 8 * hexCubicConst * ε ^ 3) < 6.28 * 0.055 := by
  have h2 : ε ^ 2 ≤ 0.1925 := by
    refine (sq_le_of_lt_hexSide_half hε hε').trans ?_
    have h3 : (1.732 : ℝ) ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h1 : ε ≤ 0.439 :=
    (pow_le_pow_iff_left₀ hε.le (by norm_num) two_ne_zero).1 (h2.trans (by norm_num))
  have h3 : ε ^ 3 ≤ 0.085 := (pow_le_pow_left₀ hε.le h1 3).trans (by norm_num)
  have h6 : ε ^ 6 ≤ 0.1925 ^ 3 := by
    rw [show ε ^ 6 = (ε ^ 2) ^ 3 by ring]; gcongr
  have hs : (√(3 / 2) * ε) ^ 6 = 27 / 8 * ε ^ 6 := by
    rw [mul_pow, show √(3 / 2) ^ 6 = (√(3 / 2) ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hT := error_triangular_le (pow_nonneg hε.le 6) h6
  have hH := error_triangular_le (x := (√(3 / 2) * ε) ^ 6) (y := 27 / 8 * 0.1925 ^ 3)
    (by positivity) (by rw [hs]; gcongr)
  rw [← pow_mul] at hT
  rw [← pow_mul (√(3 / 2) * ε)] at hH
  have hC : 9 / 8 * hexCubicConst * ε ^ 3 ≤ 9 / 8 * (5 / 2) * 0.085 := by
    have := hexCubicConst_le
    gcongr
  refine (add_le_add hT (add_le_add hH hC)).trans_lt ?_
  norm_num

/-- The sum of the errors in the comparison of the square and the hexagonal arrangements. -/
private lemma error_square_hexagonal (hε : 0 < ε) (hε' : ε < hexSide / 2) :
    ((3 / 4 * ε ^ 4 + 1 / 4 * ε ^ 8) * (1 + (3 / 4 * ε ^ 4 + 1 / 4 * ε ^ 8)) +
        (latticeConst 4 squareLattice - 5 / 4) * (ε ^ 4 * (1 + ε ^ 4 / 16))) +
      (latticeConst 6 triangularLattice * ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) +
        ((7 / 8 * (ε ^ 3 / hexSide ^ 3) + 1 / 8 * (ε ^ 3 / hexSide ^ 3) ^ 2) *
            (1 + (7 / 8 * (ε ^ 3 / hexSide ^ 3) + 1 / 8 * (ε ^ 3 / hexSide ^ 3) ^ 2)) +
          9 / 8 * (hexCubicConst * ε ^ 3 - 9 / 8 * (ε ^ 3 / hexSide ^ 3)))) <
      6.28 * 0.042 := by
  have hd := hexSide_pos
  have h2 := sq_le_of_lt_hexSide_half hε hε'
  have h4 : ε ^ 4 ≤ 1 / 27 := by
    rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]
    refine (pow_le_pow_left₀ (sq_nonneg ε) h2 2).trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h6 : ε ^ 6 ≤ 0.1925 ^ 3 := by
    have h : ε ^ 2 ≤ 0.1925 := by
      refine h2.trans ?_
      have h3 : (1.732 : ℝ) ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [show ε ^ 6 = (ε ^ 2) ^ 3 by ring]; gcongr
  have hs : (√(3 / 2) * ε) ^ 6 = 27 / 8 * ε ^ 6 := by
    rw [mul_pow, show √(3 / 2) ^ 6 = (√(3 / 2) ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  have hS := error_square_le (pow_nonneg hε.le 4) h4
  rw [← pow_mul] at hS
  have hH := error_triangular_le (x := (√(3 / 2) * ε) ^ 6) (y := 27 / 8 * 0.1925 ^ 3)
    (by positivity) (by rw [hs]; gcongr)
  rw [← pow_mul (√(3 / 2) * ε)] at hH
  set w : ℝ := ε ^ 3 / hexSide ^ 3 with hw
  have : 0 ≤ w := by positivity
  have hw8 : w ≤ 1 / 8 := by
    rw [hw, div_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ hε.le hε'.le 3).trans_eq ?_
    ring
  have hy : (7 / 8 * w + 1 / 8 * w ^ 2) * (1 + (7 / 8 * w + 1 / 8 * w ^ 2)) ≤
      (7 / 8 * (1 / 8) + 1 / 8 * (1 / 8) ^ 2) *
        (1 + (7 / 8 * (1 / 8) + 1 / 8 * (1 / 8) ^ 2)) := by
    gcongr
  have hd3 : hexSide ^ 3 ≤ 0.676 := by
    have h : hexSide ≤ 0.8775 := by
      have h3 : (1.732 : ℝ) ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
      refine (pow_le_pow_iff_left₀ hd.le (by norm_num) two_ne_zero).1 ?_
      rw [hexSide_sq, div_le_iff₀ (by positivity)]
      linarith
    exact (pow_le_pow_left₀ hd.le h 3).trans (by norm_num)
  have hC : hexCubicConst * ε ^ 3 - 9 / 8 * w ≤ 1 / 8 * (5 / 2 * 0.676 - 9 / 8) := by
    have he : ε ^ 3 = w * hexSide ^ 3 := by rw [hw]; field_simp
    have h1 : hexCubicConst * hexSide ^ 3 ≤ 5 / 2 * 0.676 := by
      have := hexCubicConst_le
      gcongr
    calc hexCubicConst * ε ^ 3 - 9 / 8 * w = w * (hexCubicConst * hexSide ^ 3 - 9 / 8) := by
          rw [he]; ring
      _ ≤ w * (5 / 2 * 0.676 - 9 / 8) := by gcongr
      _ ≤ 1 / 8 * (5 / 2 * 0.676 - 9 / 8) := by gcongr
  refine (add_le_add hS (add_le_add hH (add_le_add hy
    (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 9 / 8))))).trans_lt ?_
  norm_num

/-- In the closed triangle with vertices at three neighbouring pads the only point congruent with
`b` or `-b` is the centre `b`. -/
private lemma eq_center_of_mem_triangle {z : ℂ}
    (hzT : z ∈ convexHull ℝ {0, (triSide : ℂ), exp (π / 3 * I) * triSide})
    (h : z - center 6 triSide ∈ triangularLattice ∨ z + center 6 triSide ∈ triangularLattice) :
    z = center 6 triSide := by
  set α : ℂ := exp (π / 3 * I) with hα
  have hd : (triSide : ℂ) ≠ 0 := ofReal_ne_zero.2 IsParam.triangular.pos.ne'
  have him : α.im ≠ 0 := IsParam.triangular.im_pos.ne'
  set T : Set ℂ := {z | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ z = (x + y * α) * triSide}
  have hconv : Convex ℝ T := by
    rintro _ ⟨x, y, hx, hy, hxy, rfl⟩ _ ⟨x', y', hx', hy', hxy', rfl⟩ a b ha hb hab
    refine ⟨a * x + b * x', a * y + b * y', by positivity, by positivity, ?_, ?_⟩
    · nlinarith
    · simp only [real_smul]
      push_cast
      ring
  have hsub : {0, (triSide : ℂ), α * triSide} ⊆ T := by
    rintro w (rfl | rfl | rfl)
    · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := convexHull_min hsub hconv hzT
  have hcoord : ∀ a b : ℝ, (a : ℂ) + b * α = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have h1 := congrArg Complex.im hab
    simp only [add_im, ofReal_im, im_ofReal_mul, zero_add, zero_im, mul_eq_zero, him,
      or_false] at h1
    rw [h1, ofReal_zero, zero_mul, add_zero, ofReal_eq_zero] at hab
    exact ⟨hab, h1⟩
  rw [center_eq_alpha, ← hα] at h ⊢
  rcases h with ⟨m, n, hmn⟩ | ⟨m, n, hmn⟩
  · obtain ⟨h1, h2⟩ := hcoord (x - 1 / 3 - m) (y - 1 / 3 - n) <| by
      refine mul_right_cancel₀ hd ?_
      push_cast
      linear_combination hmn
    have hm : (-1 : ℝ) < m := by linarith
    have hn : (-1 : ℝ) < n := by linarith
    have hs : (m : ℝ) + n < 1 := by linarith
    norm_cast at hm hn hs
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    rw [Int.cast_zero] at h1 h2
    rw [show x = 1 / 3 by linarith, show y = 1 / 3 by linarith]
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := hcoord (x + 1 / 3 - m) (y + 1 / 3 - n) <| by
      refine mul_right_cancel₀ hd ?_
      push_cast
      linear_combination hmn
    have hm : (0 : ℝ) < m := by linarith
    have hn : (0 : ℝ) < n := by linarith
    have hs : (m : ℝ) + n < 2 := by linarith
    norm_cast at hm hn hs
    omega

/-! ## Section 2: the model -/

/-- **The boundary value problem (2.1) is well posed** for the square and the triangular
arrangement: there is a bounded solution, and any two agree. -/
theorem wellPosed_lattice (h : IsParam q d α) (hε : 0 < ε) :
    (∃ u, IsVoltage (lattice d α) ε u) ∧ ∀ u v, IsVoltage (lattice d α) ε u →
      IsVoltage (lattice d α) ε v → EqOn u v (closure (region (lattice d α) ε)) := by
  exact ⟨h.exists_isVoltage hε, fun u v hu hv ↦
    hu.eqOn hv h.locFinite ⟨0, zero_mem_lattice⟩ hε⟩

/-- **The boundary value problem (2.1) is well posed** for the hexagonal arrangement. -/
theorem wellPosed_hexagonal (hε : 0 < ε) :
    (∃ u, IsVoltage hexagonalVertices ε u) ∧ ∀ u v, IsVoltage hexagonalVertices ε u →
      IsVoltage hexagonalVertices ε v → EqOn u v (closure (region hexagonalVertices ε)) := by
  exact ⟨exists_isVoltage_hexagonal hε, fun u v hu hv ↦
    hu.eqOn hv locFinite_hexagonalVertices ⟨_, hexSide_mem_hexagonalVertices⟩ hε⟩

/-- **The scaling law of Section 2**: if the radius of the pads and the distance between them change
by a factor `r`, the maximum voltage drop changes by a factor `r²`. -/
theorem maxDrop_scale (P : Set ℂ) (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    maxDrop ((fun z ↦ r * z) '' P) (r * ε) = r ^ 2 * maxDrop P ε := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hreg : ∀ w : ℂ, w ∈ region ((fun z ↦ r * z) '' P) (r * ε) ↔ w / r ∈ region P ε := by
    intro w
    simp only [mem_region_iff, forall_mem_image]
    refine forall₂_congr fun a _ ↦ ?_
    have h : w - r * a = r * (w / r - a) := by field_simp
    rw [h, norm_mul, norm_real, Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]
  have hP : (fun z : ℂ ↦ (r⁻¹ : ℝ) * z) '' ((fun z ↦ r * z) '' P) = P := by
    rw [image_image]
    simp [hr0]
  have hε : r⁻¹ * (r * ε) = ε := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hset : {v | ∃ u, IsVoltage ((fun z ↦ r * z) '' P) (r * ε) u ∧
        ∃ z ∈ region ((fun z ↦ r * z) '' P) (r * ε), v = -u z} =
      r ^ 2 • {v | ∃ u, IsVoltage P ε u ∧ ∃ z ∈ region P ε, v = -u z} := by
    ext v
    rw [mem_smul_set]
    constructor
    · rintro ⟨u, hu, z, hz, rfl⟩
      have hu' := hu.scale (inv_pos.2 hr)
      rw [hP, hε] at hu'
      refine ⟨-(r⁻¹ ^ 2 * u z), ⟨_, hu', z / r, (hreg z).1 hz, ?_⟩, ?_⟩
      · rw [ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ z hr0]
      · rw [smul_eq_mul]
        field_simp
    · rintro ⟨_, ⟨u, hu, z, hz, rfl⟩, rfl⟩
      have hzr : (r : ℂ) * z / r = z := mul_div_cancel_left₀ z hr0
      refine ⟨_, hu.scale hr, r * z, (hreg _).2 (by rwa [hzr]), ?_⟩
      rw [hzr, smul_eq_mul, mul_neg]
  rw [maxDrop, hset, Real.sSup_smul_of_nonneg (sq_nonneg r), smul_eq_mul, maxDrop]

/-- **Section 2**: in the three arrangements the number of pads in a large disc divided by the area
of the disc tends to `1`; so pads of radius `ε` have areal density `π ε²` in the three cases. -/
theorem areal_density {P : Set ℂ}
    (hP : P = squareLattice ∨ P = triangularLattice ∨ P = hexagonalVertices) :
    Tendsto (fun R : ℝ ↦ ((P ∩ closedBall 0 R).ncard : ℝ) / (π * R ^ 2)) atTop (𝓝 1) := by
  rcases hP with rfl | rfl | rfl
  · simpa only [HasUnitDensity, squareLattice, ofReal_one] using IsParam.square.hasUnitDensity
  · exact IsParam.triangular.hasUnitDensity
  · exact hasUnitDensity_hexagonalVertices

/-- **Section 2**: the number of pads per unit of area for arrangements with sides `d₁`, `d₂`, `d₃`
is `1 / d₁²`, `2 / (√3 d₂²)` and `4 / (3√3 d₃²)`; the areal densities of pads of radius `ε` in the
paper are these numbers multiplied by `π ε²`. -/
theorem areal_density_sides {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ ↦ ((lattice s I ∩ closedBall 0 R).ncard : ℝ) / (π * R ^ 2)) atTop
        (𝓝 (1 / s ^ 2)) ∧
      Tendsto (fun R : ℝ ↦ ((lattice s (exp (π / 3 * I)) ∩ closedBall 0 R).ncard : ℝ) /
        (π * R ^ 2)) atTop (𝓝 (2 / (√3 * s ^ 2))) ∧
      Tendsto (fun R : ℝ ↦ (((lattice s (exp (π / 3 * I)) \
        lattice (√3 * s * exp (π / 6 * I)) (exp (π / 3 * I))) ∩ closedBall 0 R).ncard : ℝ) /
          (π * R ^ 2)) atTop (𝓝 (4 / (3 * √3 * s ^ 2))) := by
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hn : ‖(s : ℂ)‖ = s := by rw [norm_real, Real.norm_of_nonneg hs.le]
  refine ⟨?_, ?_, tendsto_ncard_hexagonal hs⟩
  · have h := tendsto_ncard_lattice (α := I) hs0 (by simp)
    rwa [hn, I_im, mul_one] at h
  · have h := tendsto_ncard_lattice hs0 IsParam.triangular.im_pos
    have him : (exp (π / 3 * I)).im = √3 / 2 := by
      rw [show (π / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, exp_ofReal_mul_I_im,
        Real.sin_pi_div_three]
    have hv : 1 / (s ^ 2 * (√3 / 2)) = 2 / (√3 * s ^ 2) := by field_simp
    rwa [hn, him, hv] at h

/-- **Section 2**: the voltage between the pads is negative. -/
theorem voltage_neg {P : Set ℂ}
    (hP : P = squareLattice ∨ P = triangularLattice ∨ P = hexagonalVertices) (hε : 0 < ε)
    (hu : IsVoltage P ε u) {z : ℂ} (hz : z ∈ region P ε) : u z < 0 := by
  rcases hP with rfl | rfl | rfl
  · have h := IsParam.square.locFinite
    rw [ofReal_one] at h
    exact hu.neg h ⟨0, zero_mem_lattice⟩ hε hz
  · exact hu.neg IsParam.triangular.locFinite ⟨0, zero_mem_lattice⟩ hε hz
  · exact hu.neg locFinite_hexagonalVertices ⟨_, hexSide_mem_hexagonalVertices⟩ hε hz

/-! ## Sections 4.1–4.4: the lattices and the `σ`-function -/

/-- **Section 4.1**, corrected: the lattice generated by `d` and `α d`, `α = e^{2πi/q}`, `q ≥ 3`, is
invariant under multiplication by `α` precisely when `q` is `3`, `4` or `6`. -/
theorem lattice_invariant_iff {q : ℕ} (hq : 3 ≤ q) {d : ℝ} (hd : 0 < d) :
    (∀ z ∈ lattice d (exp (2 * π * I / q)),
      exp (2 * π * I / q) * z ∈ lattice d (exp (2 * π * I / q))) ↔ q = 3 ∨ q = 4 ∨ q = 6 := by
  rw [forall_mul_mem_lattice_iff (ofReal_ne_zero.2 hd.ne'), exists_sq_eq_iff hq]

/-- **Quasi-periodicity (4.8)** of the `σ`-function of a lattice with periods `2w₁ = d` and
`2w₃ = α d`. -/
theorem quasiPeriodicity {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) (z : ℂ) (m n : ℤ) :
    sigma (lattice d α) (z + (m * d + n * (α * d))) =
      (-1) ^ (m + n + m * n) *
        exp ((z + (m * d + n * (α * d)) / 2) *
          (2 * m * zeta (lattice d α) (d / 2) + 2 * n * zeta (lattice d α) (α * d / 2))) *
        sigma (lattice d α) z := by
  exact sigma_add_lattice hd hα z m n

/-- **Lemma 1**, square lattice. -/
theorem lemma1_square : zeta squareLattice (1 / 2) = π / 2 ∧
    zeta squareLattice (I / 2) = -(I * π / 2) := by
  have h1 := IsParam.square.zeta_first_eq
  have h2 := IsParam.square.zeta_second_eq
  rw [ofReal_one] at h1 h2
  rw [mul_one] at h2
  refine ⟨?_, ?_⟩
  · rw [squareLattice, h1, mul_one]
  · rw [squareLattice, h2, conj_I]
    ring

/-- **Lemma 1**, triangular lattice. -/
theorem lemma1_triangular :
    zeta triangularLattice (triSide / 2) = (π / (√2 * 3 ^ (1 / 4 : ℝ)) : ℝ) ∧
      zeta triangularLattice (exp (π / 3 * I) * triSide / 2) =
        (π / (√2 * 3 ^ (1 / 4 : ℝ)) : ℝ) * exp (-(π / 3 * I)) := by
  have h1 := IsParam.triangular.zeta_first_eq
  have h2 := IsParam.triangular.zeta_second_eq
  have hv : π * triSide / 2 = π / (√2 * 3 ^ (1 / 4 : ℝ)) := by
    have h2' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have : (0 : ℝ) < 3 ^ (1 / 4 : ℝ) := by positivity
    rw [triSide]
    field_simp
    linear_combination h2'
  have hv' : (π : ℂ) * triSide / 2 = (π / (√2 * 3 ^ (1 / 4 : ℝ)) : ℝ) := by
    rw [← hv]; push_cast; ring
  have hc : conj (exp (π / 3 * I)) = exp (-(π / 3 * I)) := by
    rw [← exp_conj, map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat, mul_neg]
  refine ⟨?_, ?_⟩
  · rw [triangularLattice, h1, hv']
  · rw [triangularLattice, h2, hv', hc]

/-- **Lemma 2**: the function `h` is periodic and invariant under the reflections in the sides of
the lattice, (4.19). -/
theorem lemma2 (h : IsParam q d α) :
    (∀ z ∉ lattice d α, ∀ l ∈ lattice d α,
      potential (lattice d α) (z + l) = potential (lattice d α) z) ∧
    ∀ (k : ℕ) (z : ℂ), potential (lattice d α) (α ^ (2 * k) * conj z) =
      potential (lattice d α) z := by
  exact ⟨fun z hz l hl ↦ h.potential_add hz hl, fun k z ↦ h.potential_pow_mul_conj k z⟩

/-! ## Section 4.5 -/

/-- **Lemma 3**, the estimate (4.21). -/
theorem lemma3 (h : IsParam q d α) {z : ℂ} (hz : ‖z‖ ^ q ≤ 3 / 5) :
    |Real.log ‖sigma (lattice d α) z‖ - Real.log ‖z‖| ≤
      latticeConst q (lattice d α) * (‖z‖ ^ q + ‖z‖ ^ (2 * q)) := by
  exact h.abs_log_norm_sigma_sub_le hz

/-- **Lemma 3**: the constants `A_4` and `A_6` as double sums, (4.22) and (4.23). -/
theorem lemma3_sums : latticeConst 4 squareLattice =
      1 / 4 * ∑' p : ({0}ᶜ : Set (ℤ × ℤ)), 1 / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ 2 ∧
    latticeConst 6 triangularLattice = √3 / 16 * ∑' p : ({0}ᶜ : Set (ℤ × ℤ)),
      1 / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2 + p.val.1 * p.val.2) ^ 3 := by
  exact ⟨latticeConst_four, latticeConst_six⟩

/-- **Lemma 3**, the numerical values (4.22) and (4.23) (`A_4 = 1.5067030099…`,
`A_6 = 0.6902094245…`). -/
theorem lemma3_values : latticeConst 4 squareLattice ∈ Ioo (1.50670300 : ℝ) 1.50670301 ∧
    |latticeConst 6 triangularLattice - 0.69020942| < 5 / 10 ^ 9 := by
  exact ⟨latticeConst_four_mem, abs_latticeConst_six_sub_lt⟩

/-- **Theorem 1.** The solution of (4.27) is
`-(2π)⁻¹ log |σ(z)| + |z|² / 4 + (2π)⁻¹ log ε - ε² / 4 + h_ε(z)`, with
`|h_ε| ≤ A_q (ε^q + ε^{2q}) / (2π)`. -/
theorem theorem1 (h : IsParam q d α) (hε : 0 < ε) (hεd : ε < d / 2)
    (hu : IsVoltage (lattice d α) ε u) {z : ℂ} (hz : z ∈ region (lattice d α) ε) :
    |u z - (-(1 / (2 * π)) * Real.log ‖sigma (lattice d α) z‖ + ‖z‖ ^ 2 / 4 +
        1 / (2 * π) * Real.log ε - ε ^ 2 / 4)| ≤
      latticeConst q (lattice d α) / (2 * π) * (ε ^ q + ε ^ (2 * q)) := by
  exact hu.abs_sub_potential_le h hε (h.pow_le hε hεd) hz

/-- **Theorem 2**, square arrangement: the estimate (4.31). -/
theorem theorem2_square (hε : 0 < ε) (hε' : ε < 1 / 2) :
    |maxDrop squareLattice ε - (1 / (2 * π) * Real.log (1 / ε) - squareConst + ε ^ 2 / 4)| ≤
      latticeConst 4 squareLattice / (2 * π) * (ε ^ 4 + ε ^ 8) := by
  have h := IsParam.square.abs_maxDrop_sub_le hε hε'
  rwa [ofReal_one, ← squareLattice, potential_center_square] at h

/-- **Theorem 2**, triangular arrangement: the estimate (4.33). -/
theorem theorem2_triangular (hε : 0 < ε) (hε' : ε < triSide / 2) :
    |maxDrop triangularLattice ε - (1 / (2 * π) * Real.log (1 / ε) - triConst + ε ^ 2 / 4)| ≤
      latticeConst 6 triangularLattice / (2 * π) * (ε ^ 6 + ε ^ 12) := by
  have h := IsParam.triangular.abs_maxDrop_sub_le hε hε'
  rwa [← triangularLattice, potential_center_triangular] at h

/-- **Theorem 2**: the numerical values (4.32) and (4.34) are correct to 12 decimal places. -/
theorem theorem2_values : |squareConst - 0.153418893205| < 5 / 10 ^ 13 ∧
    |triConst - 0.166549975068| < 5 / 10 ^ 13 := by
  exact ⟨abs_squareConst_sub_lt, abs_triConst_sub_lt⟩

/-- The values of `σ` at the centres of the cells, quoted in the proof of Theorem 2 from Abramowitz
and Stegun. -/
theorem sigma_centers :
    sigma squareLattice ((1 + I) / 2) =
        (2 * √π / Real.Gamma (1 / 4) ^ 2 * √2 : ℝ) * exp ((1 + I) * π / 4) ∧
      sigma triangularLattice (1 / √3 * exp (π / 6 * I) * triSide) =
        (2 * √2 * π / (3 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3) * Real.exp (π / (3 * √3)) : ℝ) *
          exp (I * π / 6) := by
  exact ⟨sigma_center_square, sigma_center_triangular⟩

/-- **Formula (3.1).** The error is in fact `O(ε⁴)`, by `theorem2_square`. -/
theorem maxDrop_square_isBigO :
    (fun ε : ℝ ↦ maxDrop squareLattice ε -
      (1 / (2 * π) * Real.log (1 / ε) - squareConst + ε ^ 2 / 4)) =O[𝓝[>] 0] fun ε ↦ ε ^ 3 := by
  refine IsBigO.of_bound (2 * (latticeConst 4 squareLattice / (2 * π))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have h1 : ε ≤ 1 := by linarith [hε.2]
  have hA : 0 ≤ latticeConst 4 squareLattice / (2 * π) := by
    unfold latticeConst; positivity
  have h4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.1.le h1 (by norm_num)
  have h8 : ε ^ 8 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.1.le h1 (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hε.1.le 3)]
  refine (theorem2_square hε.1 hε.2).trans ?_
  exact (mul_le_mul_of_nonneg_left (by linarith : ε ^ 4 + ε ^ 8 ≤ 2 * ε ^ 3) hA).trans_eq
    (by ring)

/-- **Formula (3.2).** -/
theorem maxDrop_triangular_isBigO :
    (fun ε : ℝ ↦ maxDrop triangularLattice ε -
      (1 / (2 * π) * Real.log (1 / ε) - triConst + ε ^ 2 / 4)) =O[𝓝[>] 0] fun ε ↦ ε ^ 6 := by
  refine IsBigO.of_bound (2 * (latticeConst 6 triangularLattice / (2 * π))) ?_
  have hd : 0 < triSide / 2 := half_pos IsParam.triangular.pos
  filter_upwards [Ioo_mem_nhdsGT (lt_min hd one_pos)] with ε hε
  have h1 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
  have hA : 0 ≤ latticeConst 6 triangularLattice / (2 * π) := by
    unfold latticeConst; positivity
  have h12 : ε ^ 12 ≤ ε ^ 6 := pow_le_pow_of_le_one hε.1.le h1 (by norm_num)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hε.1.le 6)]
  refine (theorem2_triangular hε.1 (hε.2.trans_le (min_le_left _ _))).trans ?_
  exact (mul_le_mul_of_nonneg_left (by linarith : ε ^ 6 + ε ^ 12 ≤ 2 * ε ^ 6) hA).trans_eq
    (by ring)

/-! ## Section 5: the hexagonal arrangement -/

/-- **Formula (3.3)** with an explicit error term: the voltage drop `-u(0)` at the centre of a
hexagon. -/
theorem hexagonal_drop (hε : 0 < ε) (hε' : ε < hexSide / 2)
    (hu : IsVoltage hexagonalVertices ε u) :
    |-u 0 - (1 / (2 * π) * Real.log (1 / ε) - hexConst + ε ^ 2 / 4)| ≤
      1 / (2 * π) * (latticeConst 6 triangularLattice *
        ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) + 9 / 8 * hexCubicConst * ε ^ 3) := by
  exact hu.abs_hexagonal_sub_le hε hε' 

/-- **Formula (3.3)**: the voltage drop at the centre of a hexagon, with an error `O(ε³)`. -/
theorem hexagonal_drop_isBigO : ∃ C : ℝ, ∀ (ε : ℝ) (u : ℂ → ℝ), 0 < ε → ε < hexSide / 2 →
    IsVoltage hexagonalVertices ε u →
      |-u 0 - (1 / (2 * π) * Real.log (1 / ε) - hexConst + ε ^ 2 / 4)| ≤ C * ε ^ 3 := by
  refine ⟨1 / (2 * π) * (latticeConst 6 triangularLattice * ((3 / 2) ^ 3 + (3 / 2) ^ 6) +
    9 / 8 * hexCubicConst), fun ε u hε hε' hu ↦ (hexagonal_drop hε hε' hu).trans ?_⟩
  have h1 : ε ≤ 1 := by
    have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    have h : hexSide ^ 2 ≤ 2 ^ 2 := by
      rw [hexSide_sq, div_le_iff₀ (by positivity)]
      linarith
    have := (pow_le_pow_iff_left₀ hexSide_pos.le zero_le_two two_ne_zero).1 h
    linarith
  have hA : 0 ≤ latticeConst 6 triangularLattice := by unfold latticeConst; positivity
  have hs : √(3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have h6 : (√(3 / 2) * ε) ^ 6 ≤ (3 / 2) ^ 3 * ε ^ 3 := by
    rw [mul_pow, show √(3 / 2) ^ 6 = (√(3 / 2) ^ 2) ^ 3 by ring, hs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le h1 (by norm_num)) (by norm_num)
  have h12 : (√(3 / 2) * ε) ^ 12 ≤ (3 / 2) ^ 6 * ε ^ 3 := by
    rw [mul_pow, show √(3 / 2) ^ 12 = (√(3 / 2) ^ 2) ^ 6 by ring, hs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le h1 (by norm_num)) (by norm_num)
  have h := mul_le_mul_of_nonneg_left (add_le_add h6 h12) hA
  rw [mul_assoc (1 / (2 * π))]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The constant in (3.3) is `|A|² / 8 - (2π)⁻¹ log |σ_R(A)|`, as in Section 5. The numerical values
of this constant and of `|σ(b)|`, `b = e^{πi/6} d / √3`, are correct to 12 decimal places. -/
theorem hexagonal_value :
    hexConst = hexSide ^ 2 / 8 - 1 / (2 * π) * Real.log ‖sigma redLattice hexSide‖ ∧
      |hexConst - 0.111391075030| < 5 / 10 ^ 13 ∧
      |‖sigma triangularLattice (1 / √3 * exp (π / 6 * I) * triSide)‖ - 0.642836690101| <
        5 / 10 ^ 13 := by
  rw [← center_six]
  exact ⟨hexConst_eq_sigma, abs_hexConst_sub_lt, abs_norm_sigma_center_sub_lt⟩

/-- The maximum voltage drop in the hexagonal arrangement is at least the drop at the centre of a
hexagon. -/
theorem hexagonal_drop_le_maxDrop (hε : 0 < ε) (hε' : ε < hexSide)
    (hu : IsVoltage hexagonalVertices ε u) : -u 0 ≤ maxDrop hexagonalVertices ε := by
  refine hu.neg_le_maxDrop locFinite_hexagonalVertices ⟨_, hexSide_mem_hexagonalVertices⟩ hε
    (mem_region_iff.2 fun a ha ↦ ?_)
  have h := hexSide_le_norm ha zero_mem_redLattice
  rw [sub_zero] at h
  rw [zero_sub, norm_neg]
  exact hε'.trans_le h

/-! ## Section 3: comparison of the arrangements -/

/-- **The triangular arrangement outperforms the square one** for all the sizes of the pads for
which the pads of the square arrangement are disjoint. -/
theorem triangular_lt_square (hε : 0 < ε) (hε' : ε < 1 / 2) :
    maxDrop triangularLattice ε < maxDrop squareLattice ε := by
  have hT := theorem2_triangular hε (hε'.trans half_lt_triSide_half)
  have hS := abs_maxDrop_square_sub_le_sharp hε hε'
  rw [potential_center_square] at hS
  have herr := error_triangular_square hε hε'
  have hC : 0.0131 ≤ triConst - squareConst := by
    have h1 := (abs_lt.1 abs_squareConst_sub_lt).2
    have h2 := (abs_lt.1 abs_triConst_sub_lt).1
    norm_num at h1 h2 ⊢
    linarith
  have hlt := lt_of_lt_two_pi_mul herr hC (by norm_num)
  rw [add_div, div_mul_eq_mul_div] at hlt
  have a := (abs_le.1 hT).2
  have b := (abs_le.1 hS).1
  ring_nf at a b hlt
  linarith only [a, b, hlt]

/-- **The triangular arrangement outperforms the hexagonal one** for all the sizes of the pads for
which the pads of the hexagonal arrangement are disjoint: the maximum voltage drop is smaller than
the drop at the centre of a hexagon. -/
theorem triangular_lt_hexagonal (hε : 0 < ε) (hε' : ε < hexSide / 2)
    (hu : IsVoltage hexagonalVertices ε u) : maxDrop triangularLattice ε < -u 0 := by
  have hε2 : ε < 1 / 2 := hε'.trans hexSide_half_lt
  have hT := theorem2_triangular hε (hε2.trans half_lt_triSide_half)
  have hH := hu.abs_hexagonal_sub_le hε hε'
  have herr := error_triangular_hexagonal hε hε'
  have hC : 0.055 ≤ triConst - hexConst := by
    have h1 := (abs_lt.1 abs_hexConst_sub_lt).2
    have h2 := (abs_lt.1 abs_triConst_sub_lt).1
    norm_num at h1 h2 ⊢
    linarith
  have hlt := lt_of_lt_two_pi_mul herr hC (by norm_num)
  rw [add_div, div_mul_eq_mul_div] at hlt
  rw [one_div_mul_eq_div] at hH
  have a := (abs_le.1 hT).2
  have b := (abs_le.1 hH).1
  ring_nf at a b hlt
  linarith only [a, b, hlt]

/-- **The square arrangement outperforms the hexagonal one** for all the sizes of the pads for which
the pads of the hexagonal arrangement are disjoint. -/
theorem square_lt_hexagonal (hε : 0 < ε) (hε' : ε < hexSide / 2)
    (hu : IsVoltage hexagonalVertices ε u) : maxDrop squareLattice ε < -u 0 := by
  have hS := abs_maxDrop_square_sub_le_sharp hε (hε'.trans hexSide_half_lt)
  rw [potential_center_square] at hS
  have hH := hu.abs_hexagonal_sub_le_sharp hε hε' (w := ε ^ 3 / hexSide ^ 3) rfl
  have herr := error_square_hexagonal hε hε'
  have hC : 0.042 ≤ squareConst - hexConst := by
    have h1 := (abs_lt.1 abs_hexConst_sub_lt).2
    have h2 := (abs_lt.1 abs_squareConst_sub_lt).1
    norm_num at h1 h2 ⊢
    linarith
  have hlt := lt_of_lt_two_pi_mul herr hC (by norm_num)
  rw [add_div] at hlt
  rw [one_div_mul_eq_div] at hH
  have a := (abs_le.1 hS).2
  have b := (abs_le.1 hH).1
  ring_nf at a b hlt
  linarith only [a, b, hlt]

/-- **The order of the three arrangements** in terms of the maximum voltage drop, for all the sizes
of the pads for which the pads are disjoint in the three of them. -/
theorem maxDrop_order (hε : 0 < ε) (hε' : ε < hexSide / 2) :
    maxDrop triangularLattice ε < maxDrop squareLattice ε ∧
      maxDrop squareLattice ε < maxDrop hexagonalVertices ε := by
  obtain ⟨u, hu⟩ := exists_isVoltage_hexagonal hε
  refine ⟨triangular_lt_square hε (hε'.trans hexSide_half_lt),
    (square_lt_hexagonal hε hε' hu).trans_le (hexagonal_drop_le_maxDrop hε ?_ hu)⟩
  linarith [hexSide_pos]

/-! ## Section 6: where the maximum voltage drop occurs -/

/-- **Section 6, square arrangement**: the maximum voltage drop occurs at the centres of the
squares, and only there. -/
theorem location_square (hε : 0 < ε) (hε' : ε < 1 / 2) (hu : IsVoltage squareLattice ε u) :
    (1 + I) / 2 ∈ region squareLattice ε ∧ maxDrop squareLattice ε = -u ((1 + I) / 2) ∧
      ∀ z ∈ region squareLattice ε,
        -u z = maxDrop squareLattice ε ↔ z - (1 + I) / 2 ∈ squareLattice := by
  have h := IsParam.square
  have hu' : IsVoltage (lattice ((1 : ℝ) : ℂ) I) ε u := by rwa [ofReal_one]
  have hb := h.center_mem_region hε'
  have hmax := hu'.maxDrop_eq h.locFinite ⟨0, zero_mem_lattice⟩ hε hb
    fun z hz ↦ hu'.center_le h hε hε' hz
  have key := fun z hz ↦ hu'.eq_center_iff h hε hε' (z := z) hz
  rw [ofReal_one] at hb hmax key
  rw [← center_four, squareLattice]
  refine ⟨hb, hmax, fun z hz ↦ ?_⟩
  have h2b : z + center 4 1 ∈ lattice 1 I ↔ z - center 4 1 ∈ lattice 1 I := by
    rw [show z + center 4 1 = z - center 4 1 + 2 * center 4 1 by ring]
    exact add_mem_lattice_iff two_mul_center_four_mem
  rw [hmax, neg_inj, key z hz, h2b, or_self]

/-- **Section 6, triangular arrangement**: the maximum voltage drop occurs at the centres of the
triangles, and only there. The centres are the points `±b + λ`, `b = e^{πi/6} d / √3`. -/
theorem location_triangular (hε : 0 < ε) (hε' : ε < triSide / 2)
    (hu : IsVoltage triangularLattice ε u) :
    1 / √3 * exp (π / 6 * I) * triSide ∈ region triangularLattice ε ∧
      maxDrop triangularLattice ε = -u (1 / √3 * exp (π / 6 * I) * triSide) ∧
      ∀ z ∈ region triangularLattice ε, -u z = maxDrop triangularLattice ε ↔
        z - 1 / √3 * exp (π / 6 * I) * triSide ∈ triangularLattice ∨
          z + 1 / √3 * exp (π / 6 * I) * triSide ∈ triangularLattice := by
  have h := IsParam.triangular
  have hb := h.center_mem_region hε'
  have hmax := hu.maxDrop_eq h.locFinite ⟨0, zero_mem_lattice⟩ hε hb
    fun z hz ↦ hu.center_le h hε hε' hz
  rw [← center_six]
  refine ⟨hb, hmax, fun z hz ↦ ?_⟩
  change maxDrop triangularLattice ε = -u (center 6 triSide) at hmax
  rw [hmax, neg_inj]
  exact hu.eq_center_iff h hε hε' hz

/-- **The Claim of Section 6**: in the triangle with vertices at three neighbouring pads the voltage
has only one minimum, at the centre of the triangle. In the paper `u` is the solution of a mixed
problem in the triangle, with zero normal derivative on the sides; by symmetry it is the restriction
of the solution between the pads. -/
theorem claim_section6 (hε : 0 < ε) (hε' : ε < triSide / 2) (hu : IsVoltage triangularLattice ε u)
    {z : ℂ} (hz : z ∈ region triangularLattice ε)
    (hzT : z ∈ convexHull ℝ {0, (triSide : ℂ), exp (π / 3 * I) * triSide})
    (hne : z ≠ 1 / √3 * exp (π / 6 * I) * triSide) :
    u (1 / √3 * exp (π / 6 * I) * triSide) < u z := by
  have h := IsParam.triangular
  rw [← center_six] at hne ⊢
  refine lt_of_le_of_ne (hu.center_le h hε hε' hz) fun heq ↦ hne ?_
  exact eq_center_of_mem_triangle hzT ((hu.eq_center_iff h hε hε' hz).1 heq.symm)

end VoltageDrop
