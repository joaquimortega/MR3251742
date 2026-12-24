/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Hexagon.Drop
public import VoltageDrop.Numerics.Constants
public import VoltageDrop.Numerics.LatticeSums

/-!
# Numerical estimates for the comparison of the arrangements

Section 3. For each pair of arrangements, the sum of the errors of the two approximations of the
voltage drop is smaller than the difference of the two constants, for all the sizes of the pads for
which the pads are disjoint. The errors are those of the sharper estimates
`abs_maxDrop_square_sub_le_sharp` and `IsVoltage.abs_hexagonal_sub_le_sharp` where Theorem 2 and
(3.3) do not suffice. Also: the error terms of (3.1) and (3.2) as `O(εⁿ)`. See
`blueprint/G_theorems.md`.
-/

open Complex Set Filter Topology Asymptotics
open scoped Real

public section

namespace VoltageDrop

variable {ε : ℝ}

/-- If `x` and `y` are approximated by `K - c₁ + e` and `K - c₂ + e` with errors `E₁ / (2π)` and
`E₂ / (2π)`, and `c₁ - c₂` is larger than the sum of the errors, then `x < y`. -/
theorem lt_of_abs_sub_le_of_abs_sub_le {x y K e c₁ c₂ E₁ E₂ B : ℝ}
    (hx : |x - (K - c₁ + e)| ≤ E₁ / (2 * π)) (hy : |y - (K - c₂ + e)| ≤ E₂ / (2 * π))
    (hE : E₁ + E₂ < 6.28 * B) (hC : B ≤ c₁ - c₂) (hB : 0 ≤ B) : x < y := by
  have hpi := Real.pi_gt_d2
  have h : E₁ / (2 * π) + E₂ / (2 * π) < c₁ - c₂ := by
    rw [← add_div, div_lt_iff₀ (by positivity)]
    calc E₁ + E₂ < 6.28 * B := hE
      _ ≤ (c₁ - c₂) * (2 * π) := by nlinarith
  linarith [(abs_le.1 hx).2, (abs_le.1 hy).1]

/-- `√3 ≥ 1.732`. -/
private lemma le_sqrt_three : (1.732 : ℝ) ≤ √3 := by rw [Real.le_sqrt] <;> norm_num

/-- `ε² ≤ 1 / (3√3)` for the pads of the hexagonal arrangement. -/
private lemma sq_le_of_lt_hexSide_half (hε : 0 < ε) (hε' : ε < hexSide / 2) :
    ε ^ 2 ≤ 1 / (3 * √3) := by
  refine (pow_le_pow_left₀ hε.le hε'.le 2).trans_eq ?_
  rw [div_pow, hexSide_sq]
  ring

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
theorem error_triangular_square (hε : 0 < ε) (hε' : ε < 1 / 2) :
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
theorem error_triangular_hexagonal (hε : 0 < ε) (hε' : ε < hexSide / 2) :
    latticeConst 6 triangularLattice * (ε ^ 6 + ε ^ 12) +
      (latticeConst 6 triangularLattice * ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) +
        9 / 8 * hexCubicConst * ε ^ 3) < 6.28 * 0.055 := by
  have h2 : ε ^ 2 ≤ 0.1925 := by
    refine (sq_le_of_lt_hexSide_half hε hε').trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [le_sqrt_three]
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
theorem error_square_hexagonal (hε : 0 < ε) (hε' : ε < hexSide / 2) :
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
      rw [div_le_iff₀ (by positivity)]
      linarith [le_sqrt_three]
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
      refine (pow_le_pow_iff_left₀ hd.le (by norm_num) two_ne_zero).1 ?_
      rw [hexSide_sq, div_le_iff₀ (by positivity)]
      linarith [le_sqrt_three]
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

/-- `C_Y - C_M ≥ 0.0131`. -/
theorem le_triConst_sub_squareConst : 0.0131 ≤ triConst - squareConst := by
  have h1 := (abs_lt.1 abs_squareConst_sub_lt).2
  have h2 := (abs_lt.1 abs_triConst_sub_lt).1
  norm_num at h1 h2 ⊢
  linarith

/-- `C_Y` exceeds the constant of the hexagonal arrangement by at least `0.055`. -/
theorem le_triConst_sub_hexConst : 0.055 ≤ triConst - hexConst := by
  have h1 := (abs_lt.1 abs_hexConst_sub_lt).2
  have h2 := (abs_lt.1 abs_triConst_sub_lt).1
  norm_num at h1 h2 ⊢
  linarith

/-- `C_M` exceeds the constant of the hexagonal arrangement by at least `0.042`. -/
theorem le_squareConst_sub_hexConst : 0.042 ≤ squareConst - hexConst := by
  have h1 := (abs_lt.1 abs_hexConst_sub_lt).2
  have h2 := (abs_lt.1 abs_squareConst_sub_lt).1
  norm_num at h1 h2 ⊢
  linarith

/-- A function bounded by `A (εᵐ + εᵏ)` for small `ε > 0`, with `n ≤ m` and `n ≤ k`, is
`O(εⁿ)`. -/
theorem isBigO_pow_of_abs_le {f : ℝ → ℝ} {A δ : ℝ} {m k n : ℕ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hm : n ≤ m) (hk : n ≤ k) (h : ∀ ε, 0 < ε → ε < δ → |f ε| ≤ A * (ε ^ m + ε ^ k)) :
    f =O[𝓝[>] 0] fun ε ↦ ε ^ n := by
  refine IsBigO.of_bound (2 * A) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with ε hε
  have h1 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hε.1.le n), mul_comm 2, mul_assoc]
  refine (h ε hε.1 (hε.2.trans_le (min_le_left _ _))).trans (mul_le_mul_of_nonneg_left ?_ hA)
  rw [two_mul]
  exact add_le_add (pow_le_pow_of_le_one hε.1.le h1 hm) (pow_le_pow_of_le_one hε.1.le h1 hk)

end VoltageDrop
