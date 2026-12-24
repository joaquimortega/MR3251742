/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Values.Gamma
public import VoltageDrop.Numerics.ArcConst

/-!
# Twelve decimal places of the constants

The values of `C_M` (4.32), `C_Y` (4.34), of the constant of (3.3) and of `|σ(b_t)|` in Section 5.
Each of `C_M`, `C_Y` and the constant of (3.3) is `log X / (2π)`, where `X` is an explicit product
of powers of `2`, `3` and of `arcConst 4` or `arcConst 6`: by the values of these integrals in terms
of `Γ` (`Values/Gamma`) these are the closed forms. The bounds of `arcConst` are in
`Numerics/ArcConst`. The logarithm is bounded by comparing `exp` at rational points with `X` through
Taylor polynomials. `|σ(b_t)|` is `e^{π/(3√3)} / X`, with the `X` of `C_Y`. See
`blueprint/F_numerics.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

/-! ## Logarithms, exponentials and roots -/

/-- An upper bound of `exp` on `[0, 1]` by its Taylor polynomial of degree `19`. -/
private theorem exp_lt_of_sum {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : ∑ m ∈ Finset.range 20, x ^ m / m.factorial +
      x ^ 20 * 21 / ((20 : ℕ).factorial * 20) < y) : Real.exp x < y :=
  (Real.exp_bound' h0 h1 (n := 20) (by norm_num)).trans_lt (lt_of_eq_of_lt (by norm_num) h)

/-- A lower bound of `exp` on `[0, ∞)` by its Taylor polynomial of degree `19`. -/
private theorem lt_exp_of_sum {x y : ℝ} (h0 : 0 ≤ x)
    (h : y < ∑ m ∈ Finset.range 20, x ^ m / m.factorial) : y < Real.exp x :=
  h.trans_le (Real.sum_le_exp_of_nonneg h0 20)

/-- `π` to twenty decimals. -/
private theorem pi_mem_d20 : π ∈ Icc (3.14159265358979323846 : ℝ) 3.14159265358979323847 :=
  ⟨le_trans (by norm_num) Real.pi_gt_d20.le, Real.pi_lt_d20.le.trans_eq (by norm_num)⟩

/-- `|log X / (2π) - v| < δ` from the exponentials of two numbers around `2πv`. -/
private theorem abs_log_div_two_pi_sub_lt {X v δ r₁ r₂ : ℝ} (h₁ : Real.exp r₁ < X)
    (h₂ : X < Real.exp r₂) (hv : 0 ≤ v - δ) (hv' : 0 ≤ v + δ)
    (hr₁ : 2 * 3.14159265358979323847 * (v - δ) ≤ r₁)
    (hr₂ : r₂ ≤ 2 * 3.14159265358979323846 * (v + δ)) :
    |Real.log X / (2 * π) - v| < δ := by
  have hX : 0 < X := (Real.exp_pos _).trans h₁
  have l1 := (Real.lt_log_iff_exp_lt hX).2 h₁
  have l2 := (Real.log_lt_iff_lt_exp hX).2 h₂
  obtain ⟨p2, p1⟩ := pi_mem_d20
  have a1 : 2 * π * (v - δ) ≤ r₁ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p1 zero_le_two) hv).trans hr₁
  have a2 : r₂ ≤ 2 * π * (v + δ) :=
    hr₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p2 zero_le_two) hv')
  have hπ : (0 : ℝ) < 2 * π := by positivity
  rw [abs_sub_lt_iff, sub_lt_iff_lt_add', sub_lt_comm, lt_div_iff₀ hπ, div_lt_iff₀ hπ]
  constructor <;> linarith

/-- Bounds of a nonnegative `n`-th root `x` of `a`. -/
private theorem mem_Icc_of_pow_eq {x a l h : ℝ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = a)
    (h0 : 0 ≤ x) (hl0 : 0 ≤ l) (hh0 : 0 ≤ h) (hl : l ^ n ≤ a) (hh : a ≤ h ^ n) : x ∈ Icc l h :=
  ⟨(pow_le_pow_iff_left₀ hl0 h0 hn).1 (hl.trans_eq hx.symm),
    (pow_le_pow_iff_left₀ h0 hh0 hn).1 (hx.trans_le hh)⟩

/-! ## The constants in terms of `arcConst` -/

/-- `C_M = log(2 arcConst 4) / (2π)`. -/
private theorem squareConst_eq_log : squareConst = Real.log (2 * arcConst 4) / (2 * π) := by
  have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h1 : (0 : ℝ) < 2 * √(2 * π) := by positivity
  have h : 2 * arcConst 4 = Real.Gamma (1 / 4) ^ 2 / (2 * √(2 * π)) := by
    rw [arcConst_four]
    ring
  rw [squareConst, h, Real.log_div (by positivity) h1.ne', Real.log_pow]
  have := Real.pi_pos.ne'
  push_cast
  field_simp

/-- The number `2^{5/6} 3^{1/4} arcConst 6`, whose logarithm is `2π C_Y`. -/
private def triArg : ℝ := 2 ^ (5 / 6 : ℝ) * 3 ^ (1 / 4 : ℝ) * arcConst 6

/-- `arcConst 6` is positive. -/
private theorem arcConst_six_pos : 0 < arcConst 6 :=
  lt_of_lt_of_le (by norm_num) arcConst_six_mem.1

/-- `2^{5/6} 3^{1/4} arcConst 6` is positive. -/
private theorem triArg_pos : 0 < triArg := by
  have := arcConst_six_pos
  unfold triArg
  positivity

/-- `C_Y = log(2^{5/6} 3^{1/4} arcConst 6) / (2π)`. -/
private theorem triConst_eq_log : triConst = Real.log triArg / (2 * π) := by
  have : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h6 := arcConst_six_pos
  have h1 : (0 : ℝ) < 2 ^ (7 / 3 : ℝ) := by positivity
  have hA : Real.log (arcConst 6) =
      3 * Real.log (Real.Gamma (1 / 3)) - 7 / 3 * Real.log 2 - Real.log π := by
    rw [arcConst_six, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul h1.ne' Real.pi_pos.ne', Real.log_rpow two_pos]
    push_cast
    ring
  have hB : Real.log (2 * √2 * π) = 3 / 2 * Real.log 2 + Real.log π := by
    rw [Real.log_mul (by positivity) Real.pi_pos.ne', Real.log_mul two_ne_zero (by positivity),
      Real.log_sqrt zero_le_two]
    ring
  rw [triConst, hB, triArg, Real.log_mul (by positivity) h6.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_rpow two_pos,
    Real.log_rpow three_pos, hA]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- Bounds of `2^{5/6}`. -/
private theorem two_rpow_mem :
    (2 : ℝ) ^ (5 / 6 : ℝ) ∈ Icc (1.781797436280678609 : ℝ) 1.781797436280678610 := by
  refine mem_Icc_of_pow_eq (n := 6) (a := 32) (by norm_num) ?_ (by positivity) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← Real.rpow_mul_natCast zero_le_two]
  norm_num

/-- Bounds of `3^{1/4}`. -/
private theorem three_rpow_mem :
    (3 : ℝ) ^ (1 / 4 : ℝ) ∈ Icc (1.316074012952492460 : ℝ) 1.316074012952492461 := by
  refine mem_Icc_of_pow_eq (n := 4) (a := 3) (by norm_num) ?_ (by positivity) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

/-- Bounds of `2^{5/6} 3^{1/4} arcConst 6`. -/
private theorem triArg_mem :
    triArg ∈ Icc (1.781797436280678609 * 1.316074012952492460 * 1.21432532394379 : ℝ)
      (1.781797436280678610 * 1.316074012952492461 * 1.21432532394380) := by
  have h2 := two_rpow_mem
  have h3 := three_rpow_mem
  have h6 := arcConst_six_mem
  have a0 := arcConst_six_pos.le
  have b0 : (0 : ℝ) ≤ 2 ^ (5 / 6 : ℝ) := by positivity
  have c0 : (0 : ℝ) ≤ 3 ^ (1 / 4 : ℝ) := by positivity
  exact ⟨mul_le_mul (mul_le_mul h2.1 h3.1 (by norm_num) b0) h6.1 (by norm_num)
      (mul_nonneg b0 c0),
    mul_le_mul (mul_le_mul h2.2 h3.2 c0 (by norm_num)) h6.2 a0 (by norm_num)⟩

/-! ## The decimals -/

/-- The value of `C_M` in (4.32) is correct to 12 decimal places. -/
theorem abs_squareConst_sub_lt : |squareConst - 0.153418893205| < 5 / 10 ^ 13 := by
  have h := arcConst_four_mem
  rw [squareConst_eq_log]
  refine abs_log_div_two_pi_sub_lt (r₁ := 0.9639593356262685048082) (r₂ := 0.9639593356325516901122)
    ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine exp_lt_of_sum (by norm_num) (by norm_num) ?_
    refine lt_of_lt_of_le (b := 2 * 1.31102877714605) ?_
      (mul_le_mul_of_nonneg_left h.1 zero_le_two)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  · refine lt_exp_of_sum (by norm_num) ?_
    refine lt_of_le_of_lt (b := 2 * 1.31102877714606)
      (mul_le_mul_of_nonneg_left h.2 zero_le_two) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- `C_Y` with an error smaller than `10^{-14}` beyond the twelve decimals. -/
private theorem exp_triConst :
    Real.exp 0.52323217812762122823971 ^ 2 < triArg ∧
      triArg < Real.exp 0.52323217813076282089155 ^ 2 := by
  have h := triArg_mem
  constructor
  · refine lt_of_lt_of_le ?_ h.1
    have : Real.exp 0.52323217812762122823971 < 1.687473058202758408 := by
      refine exp_lt_of_sum (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact (pow_lt_pow_left₀ this (Real.exp_pos _).le two_ne_zero).trans (by norm_num)
  · refine lt_of_le_of_lt h.2 ?_
    have : (1.687473058208059740 : ℝ) < Real.exp 0.52323217813076282089155 := by
      refine lt_exp_of_sum (by norm_num) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial_succ]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ this (by norm_num) two_ne_zero)

/-- The value of `C_Y` in (4.34) is correct to 12 decimal places. -/
theorem abs_triConst_sub_lt : |triConst - 0.166549975068| < 5 / 10 ^ 13 := by
  have h := exp_triConst
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul] at h
  rw [triConst_eq_log]
  exact abs_log_div_two_pi_sub_lt h.1 h.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The value of the constant in (3.3) is correct to 12 decimal places. -/
theorem abs_hexConst_sub_lt : |hexConst - 0.111391075030| < 5 / 10 ^ 13 := by
  have h13 : (2 : ℝ) ^ (1 / 3 : ℝ) ∈
      Icc (1.259921049894873164 : ℝ) 1.259921049894873165 := by
    refine mem_Icc_of_pow_eq (n := 3) (a := 2) (by norm_num) ?_ (by positivity) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [← Real.rpow_mul_natCast zero_le_two]
    norm_num
  set X : ℝ := 2 ^ (1 / 3 : ℝ) * 3 ^ (1 / 4 : ℝ) * arcConst 6 with hX
  have h3 := three_rpow_mem
  have h6 := arcConst_six_mem
  have a0 := arcConst_six_pos
  have b0 : (0 : ℝ) < 2 ^ (1 / 3 : ℝ) := by positivity
  have c0 : (0 : ℝ) < 3 ^ (1 / 4 : ℝ) := by positivity
  have hlo : (1.259921049894873164 * 1.316074012952492460 * 1.21432532394379 : ℝ) ≤ X :=
    mul_le_mul (mul_le_mul h13.1 h3.1 (by norm_num) b0.le) h6.1 (by norm_num)
      (mul_nonneg b0.le c0.le)
  have hhi : X ≤ 1.259921049894873165 * 1.316074012952492461 * 1.21432532394380 :=
    mul_le_mul (mul_le_mul h13.2 h3.2 c0.le (by norm_num)) h6.2 a0.le (by norm_num)
  have heq : hexConst = Real.log X / (2 * π) := by
    have hp : triArg = √2 * X := by
      have h56 : (2 : ℝ) ^ (5 / 6 : ℝ) = √2 * 2 ^ (1 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
        norm_num
      rw [triArg, hX, h56]
      ring
    have hX0 : 0 < X := by positivity
    rw [hexConst_eq, triConst_eq_log, hp, Real.log_mul (by positivity) hX0.ne',
      Real.log_sqrt zero_le_two]
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [heq]
  refine abs_log_div_two_pi_sub_lt (r₁ := 0.6998907659762933222837) (r₂ := 0.6998907659825765075885)
    ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine exp_lt_of_sum (by norm_num) (by norm_num) (lt_of_lt_of_le ?_ hlo)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  · refine lt_exp_of_sum (by norm_num) (lt_of_le_of_lt hhi ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- The numerical value of `|σ(b_t)|` in Section 5 is correct to 12 decimal places. -/
theorem abs_norm_sigma_center_sub_lt :
    |‖sigma triangularLattice (center 6 triSide)‖ - 0.642836690101| < 5 / 10 ^ 13 := by
  set S : ℝ := ‖sigma triangularLattice (center 6 triSide)‖ with hS
  have hA := arcConst_six_pos
  have hS0 : 0 < S := by
    have h3 : 0 < S ^ 3 := by
      have : (0 : ℝ) < triSide := IsParam.triangular.pos
      rw [hS, norm_sigma_center_triangular]
      positivity
    exact (Odd.pow_pos_iff (by decide : Odd 3)).1 h3
  have hlog : Real.log S = π / (3 * √3) - Real.log triArg := by
    have h := potential_center_triangular
    rw [potential, norm_center_six_sq, triConst_eq_log, ← hS] at h
    have hπ := Real.pi_pos.ne'
    have h30 : √3 ≠ 0 := (Real.sqrt_pos.2 three_pos).ne'
    field_simp at h ⊢
    linear_combination (-1 / 4 : ℝ) * h
  have hE : S = Real.exp (π / (3 * √3)) / triArg := by
    rw [← Real.exp_log hS0, hlog, Real.exp_sub, Real.exp_log triArg_pos]
  obtain ⟨s1, s2⟩ := sqrt_three_mem_d20
  obtain ⟨p2, p1⟩ := pi_mem_d20
  have e1 : (3.14159265358979323846 / (3 * 1.73205080756887729353) : ℝ) ≤ π / (3 * √3) :=
    div_le_div₀ Real.pi_pos.le p2 (by positivity) (by linarith)
  have e2 : π / (3 * √3) ≤ 3.14159265358979323847 / (3 * 1.73205080756887729352) :=
    div_le_div₀ (by norm_num) p1 (by norm_num) (by linarith)
  have l : (1.830519466555609661 : ℝ) < Real.exp (π / (3 * √3)) := by
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 e1)
    refine lt_exp_of_sum (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have u : Real.exp (π / (3 * √3)) < (1.830519466555609682 : ℝ) := by
    refine lt_of_le_of_lt (Real.exp_le_exp.2 e2) ?_
    refine exp_lt_of_sum (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have h := triArg_mem
  rw [hE, abs_sub_lt_iff, sub_lt_iff_lt_add', sub_lt_comm, lt_div_iff₀ triArg_pos,
    div_lt_iff₀ triArg_pos]
  constructor
  · refine u.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left h.1 (by norm_num)))
    norm_num
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (by norm_num)) (lt_trans ?_ l)
    norm_num

end VoltageDrop
