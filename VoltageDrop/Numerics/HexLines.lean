/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Bounds for the sums of inverse cubes of distances over a line

The sum of the unimodal function `t ↦ (y² + t²)^{-3/2}` over an arithmetic progression of step
`√3` is at most some explicit terms plus an integral, computed with the primitive
`t / (y² √(y² + t²))`. There is a general bound (`tsum_line_le`) and a sharper one for each of the
two nearest lines of the hexagonal arrangement, at distances `1` and `1/2` (`tsum_line_one`,
`tsum_line_oneHalf`). See `blueprint/F_numerics.md`.
-/

open Filter Topology Set

@[expose] public noncomputable section

namespace VoltageDrop

/-- The function `(y² + t²)^{-3/2}`. -/
def invCube (y t : ℝ) : ℝ := 1 / √(y ^ 2 + t ^ 2) ^ 3

/-- The primitive `t / (y² √(y² + t²))` of `invCube y`. -/
private def invCubePrim (y t : ℝ) : ℝ := t / (y ^ 2 * √(y ^ 2 + t ^ 2))

/-- `invCube` is nonnegative. -/
private theorem invCube_nonneg (y t : ℝ) : 0 ≤ invCube y t := by unfold invCube; positivity

/-- `invCube y` is even. -/
private theorem invCube_neg (y t : ℝ) : invCube y (-t) = invCube y t := by
  rw [invCube, neg_sq, invCube]

/-- `invCubePrim y` is a primitive of `invCube y`. -/
private theorem hasDerivAt_invCubePrim {y : ℝ} (hy : y ≠ 0) (t : ℝ) :
    HasDerivAt (invCubePrim y) (invCube y t) t := by
  have h0 : 0 < y ^ 2 + t ^ 2 := by positivity
  have hs : √(y ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hsq : √(y ^ 2 + t ^ 2) ^ 2 = y ^ 2 + t ^ 2 := Real.sq_sqrt h0.le
  have h1 : HasDerivAt (fun t : ℝ ↦ y ^ 2 + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (y ^ 2)
  have h := (hasDerivAt_id t).div ((h1.sqrt h0.ne').const_mul (y ^ 2))
    (mul_ne_zero (pow_ne_zero 2 hy) hs)
  refine h.congr_deriv ?_
  simp only [invCube, id]
  field_simp
  rw [hsq]
  ring

/-- The primitive is at most `1/y²`. -/
private theorem invCubePrim_le {y : ℝ} (hy : y ≠ 0) (t : ℝ) : invCubePrim y t ≤ 1 / y ^ 2 := by
  have h0 : 0 < y ^ 2 + t ^ 2 := by positivity
  have := Real.sqrt_pos.2 h0
  have ht : t ≤ √(y ^ 2 + t ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg y))
  rw [invCubePrim, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg y)

/-- The value at the right end point bounds the integral from below. -/
private theorem mul_invCube_le {y a h : ℝ} (hy : y ≠ 0) (ha : 0 ≤ a) (hh : 0 < h) :
    h * invCube y (a + h) ≤ invCubePrim y (a + h) - invCubePrim y a := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (invCubePrim y) (invCube y)
    (lt_add_of_pos_right a hh)
    (fun t _ ↦ (hasDerivAt_invCubePrim hy t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_invCubePrim hy t)
  rw [add_sub_cancel_left, eq_div_iff hh.ne'] at he
  rw [← he, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hh.le
  have hc0 : 0 < c := ha.trans_lt hc.1
  have h0 : 0 < y ^ 2 + c ^ 2 := by positivity
  refine one_div_le_one_div_of_le (pow_pos (Real.sqrt_pos.2 h0) 3)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 3)
  exact add_le_add le_rfl (pow_le_pow_left₀ hc0.le hc.2.le 2)

/-- The tail of the sum over a half line. -/
private theorem tail_le {y a : ℝ} (hy : y ≠ 0) (ha : 0 ≤ a) :
    Summable (fun k : ℕ ↦ invCube y (a + √3 * (k + 1))) ∧
      ∑' k : ℕ, invCube y (a + √3 * (k + 1)) ≤ (1 / y ^ 2 - invCubePrim y a) / √3 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 three_pos
  have hb (n : ℕ) : ∑ k ∈ Finset.range n, invCube y (a + √3 * (k + 1)) ≤
      (1 / y ^ 2 - invCubePrim y a) / √3 := by
    rw [le_div_iff₀ h3, Finset.sum_mul]
    have hstep (k : ℕ) : invCube y (a + √3 * (k + 1)) * √3 ≤
        invCubePrim y (a + √3 * (k + 1 : ℕ)) - invCubePrim y (a + √3 * k) := by
      have h := mul_invCube_le hy (a := a + √3 * k) (by positivity) h3
      rw [mul_comm, show a + √3 * k + √3 = a + √3 * (k + 1) by ring] at h
      rwa [Nat.cast_add_one]
    refine (Finset.sum_le_sum fun k _ ↦ hstep k).trans ?_
    rw [Finset.sum_range_sub (fun k : ℕ ↦ invCubePrim y (a + √3 * k)), Nat.cast_zero, mul_zero,
      add_zero]
    exact sub_le_sub_right (invCubePrim_le hy _) _
  exact ⟨summable_of_sum_range_le (fun k ↦ invCube_nonneg _ _) hb,
    Real.tsum_le_of_sum_range_le (fun k ↦ invCube_nonneg _ _) hb⟩

/-- The sum of `invCube y` over a half line converges. -/
private theorem summable_half {y a : ℝ} (hy : y ≠ 0) (ha : 0 ≤ a) :
    Summable fun k : ℕ ↦ invCube y (a + √3 * k) := by
  refine (summable_nat_add_iff 1).1 ?_
  simpa only [Nat.cast_add_one] using (tail_le hy ha).1

/-- The sum over a half line is at most the first term plus the bound of the tail. -/
private theorem tsum_half_le {y a : ℝ} (hy : y ≠ 0) (ha : 0 ≤ a) :
    ∑' k : ℕ, invCube y (a + √3 * k) ≤
      invCube y a + (1 / y ^ 2 - invCubePrim y a) / √3 := by
  rw [(summable_half hy ha).tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_add_one]
  exact add_le_add le_rfl (tail_le hy ha).2

/-- The sum over a line containing the foot of the perpendicular. -/
private theorem tsum_line_zero {y : ℝ} (hy : y ≠ 0) :
    ∑' k : ℤ, invCube y (√3 * k) =
      invCube y 0 + 2 * ∑' k : ℕ, invCube y (√3 + √3 * k) := by
  have h := summable_half hy (Real.sqrt_nonneg 3)
  set f : ℤ → ℝ := fun k ↦ invCube y (√3 * k)
  have he (k : ℤ) : f (-k) = f k := by simp only [f, Int.cast_neg, mul_neg, invCube_neg]
  have h1 (n : ℕ) : invCube y (√3 + √3 * n) = f (n + 1 : ℕ) := by
    simp only [f]
    push_cast
    rw [mul_add, mul_one, add_comm]
  have hp : Summable fun n : ℕ ↦ f n := (summable_nat_add_iff 1).1 (h.congr h1)
  have hf : Summable f := hp.of_nat_of_neg (hp.congr fun n ↦ (he n).symm)
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he hf,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f n), tsum_congr h1]
  simp only [f, Int.cast_zero, mul_zero, nsmul_eq_mul, Nat.cast_ofNat]

/-- The sum over a line with the foot of the perpendicular in the middle of two points. -/
private theorem tsum_line_half {y : ℝ} (hy : y ≠ 0) :
    ∑' k : ℤ, invCube y (√3 * (k + 1 / 2)) = 2 * ∑' k : ℕ, invCube y (√3 / 2 + √3 * k) := by
  have h := (summable_half hy (a := √3 / 2) (by positivity))
  have h1 : HasSum (fun n : ℕ ↦ invCube y (√3 * (((n : ℤ) : ℝ) + 1 / 2)))
      (∑' k : ℕ, invCube y (√3 / 2 + √3 * k)) :=
    h.hasSum.congr_fun fun n ↦ by push_cast; congr 1; ring
  have h2 : HasSum (fun n : ℕ ↦ invCube y (√3 * (((-((n : ℤ) + 1) : ℤ) : ℝ) + 1 / 2)))
      (∑' k : ℕ, invCube y (√3 / 2 + √3 * k)) :=
    h.hasSum.congr_fun fun n ↦ by
      rw [← invCube_neg]
      push_cast
      congr 1
      ring
  rw [(HasSum.of_nat_of_neg_add_one
    (f := fun k : ℤ ↦ invCube y (√3 * (k + 1 / 2))) h1 h2).tsum_eq, two_mul]

/-- The bound of the sum over a line, for the two phases: the maximum plus the integral. -/
theorem tsum_line_le {y : ℝ} (hy : 0 < y) :
    ∑' k : ℤ, invCube y (√3 * k) ≤ 1 / y ^ 3 + 2 / √3 / y ^ 2 ∧
      ∑' k : ℤ, invCube y (√3 * (k + 1 / 2)) ≤ 1 / y ^ 3 + 2 / √3 / y ^ 2 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 three_pos
  have h0 : invCube y 0 = 1 / y ^ 3 := by
    rw [invCube, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hy.le]
  constructor
  · rw [tsum_line_zero hy.ne', h0]
    have h := (tail_le hy.ne' (le_refl (0 : ℝ))).2
    simp only [zero_add, invCubePrim, zero_div, sub_zero] at h
    have e : ∑' k : ℕ, invCube y (√3 + √3 * k) = ∑' k : ℕ, invCube y (√3 * (k + 1)) :=
      tsum_congr fun k ↦ by rw [mul_add, mul_one, add_comm]
    rw [e]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h zero_le_two).trans_eq ?_)
    ring
  · rw [tsum_line_half hy.ne']
    refine (mul_le_mul_of_nonneg_left (tsum_half_le hy.ne' (by positivity)) zero_le_two).trans ?_
    have h := mul_invCube_le hy.ne' (le_refl (0 : ℝ)) (h := √3 / 2) (by positivity)
    have hz : invCubePrim y 0 = 0 := zero_div _
    rw [zero_add, hz, sub_zero] at h
    have hm : invCube y (√3 / 2) ≤ 1 / y ^ 3 := by
      refine one_div_le_one_div_of_le (pow_pos hy 3) (pow_le_pow_left₀ hy.le ?_ 3)
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have h' : invCube y (√3 / 2) / 2 ≤ invCubePrim y (√3 / 2) / √3 := by
      rw [le_div_iff₀ h3]
      exact le_of_eq_of_le (by ring) h
    have e : (1 / y ^ 2 - invCubePrim y (√3 / 2)) / √3 =
        1 / √3 / y ^ 2 - invCubePrim y (√3 / 2) / √3 := by ring
    have e' : 2 / √3 / y ^ 2 = 2 * (1 / √3 / y ^ 2) := by ring
    rw [e, e']
    linarith

/-- The line at distance `1` from the vertex, with three explicit points. -/
theorem tsum_line_one : ∑' k : ℤ, invCube 1 (√3 * k) ≤ 1.406 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have l : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have : √3 ≤ 1.7321 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : √(1 ^ 2 + √3 ^ 2) = 2 := by
    rw [h3, show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h0 : invCube 1 0 = 1 := by simp [invCube]
  have h1 : invCube 1 √3 = 1 / 8 := by rw [invCube, h2]; norm_num
  have hP : invCubePrim 1 √3 = √3 / 2 := by rw [invCubePrim, h2]; ring
  have h := tsum_half_le (y := 1) one_ne_zero (Real.sqrt_nonneg 3)
  rw [h1, hP] at h
  have hb : (1 / (1 : ℝ) ^ 2 - √3 / 2) / √3 ≤ 0.078 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [tsum_line_zero one_ne_zero, h0]
  linarith

/-- The line at distance `1 / 2` from the vertex, with two explicit pairs of points. -/
theorem tsum_line_oneHalf : ∑' k : ℤ, invCube (1 / 2) (√3 * (k + 1 / 2)) ≤ 2.192 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have l : (1.73205 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have : √3 ≤ 1.73206 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have l7 : (2.64575 : ℝ) ≤ √7 := Real.le_sqrt_of_sq_le (by norm_num)
  have u7 : √7 ≤ 2.64576 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have e1 : √((1 / 2) ^ 2 + (√3 / 2) ^ 2) = 1 := by
    rw [div_pow, div_pow, h3, show (1 : ℝ) ^ 2 / 2 ^ 2 + 3 / 2 ^ 2 = 1 by norm_num,
      Real.sqrt_one]
  have e7 : √((1 / 2) ^ 2 + (√3 / 2 + √3) ^ 2) = √7 := by
    congr 1
    linear_combination (9 / 4 : ℝ) * h3
  have h1 : invCube (1 / 2) (√3 / 2) = 1 := by rw [invCube, e1]; norm_num
  have h2 : invCube (1 / 2) (√3 / 2 + √3) ≤ 0.054 := by
    rw [invCube, e7, show √7 ^ 3 = 7 * √7 by rw [pow_succ, h7], div_le_iff₀ (by positivity)]
    linarith
  have hP : invCubePrim (1 / 2) (√3 / 2 + √3) = 6 * √3 / √7 := by
    rw [invCubePrim, e7]
    ring
  have hb : (1 / (1 / 2 : ℝ) ^ 2 - 6 * √3 / √7) / √3 ≤ 0.0417 := by
    have h67 : 3.9279 ≤ 6 * √3 / √7 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ha : (0 : ℝ) ≤ √3 / 2 := by positivity
  have hy : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have ht := tsum_half_le hy (a := √3 / 2 + √3) (by positivity)
  rw [hP] at ht
  have e : ∑' k : ℕ, invCube (1 / 2) (√3 / 2 + √3 * k) =
      1 + ∑' k : ℕ, invCube (1 / 2) (√3 / 2 + √3 + √3 * k) := by
    rw [(summable_half hy ha).tsum_eq_zero_add, Nat.cast_zero, mul_zero, add_zero, h1]
    congr 1
    exact tsum_congr fun k ↦ by push_cast; congr 1; ring
  rw [tsum_line_half hy, e]
  linarith

end VoltageDrop
