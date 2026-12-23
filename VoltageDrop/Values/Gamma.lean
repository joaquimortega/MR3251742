/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Values.HalfPeriod

/-!
# The values of `σ` at the centres in terms of the Gamma function

Proof of the closed forms (4.32) and (4.34). See `blueprint/E_values.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

/-- The substitution `x = s^q` in the integral `arcConst q`. -/
private theorem arcConst_eq_integral_rpow {q : ℕ} (hq : 0 < q) :
    arcConst q = ∫ x in (0 : ℝ)..1, (q : ℝ)⁻¹ * (x ^ ((q : ℝ)⁻¹ - 1) * (1 - x) ^ (-(1 / 2) : ℝ))
    := by
  set p : ℝ := (q : ℝ)⁻¹
  have hp0 : 0 < p := inv_pos.2 (Nat.cast_pos.2 hq)
  have hpow {x : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ q = x := Real.rpow_inv_natCast_pow hx hq.ne'
  have himg : (fun x : ℝ ↦ x ^ p) '' Ioo 0 1 = Ioo 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_lt_one hx.1.le hx.2 hp0⟩
    · intro y hy
      refine ⟨y ^ q, ⟨pow_pos hy.1 q, pow_lt_one₀ hy.1.le hy.2 hq.ne'⟩, ?_⟩
      exact Real.pow_rpow_inv_natCast hy.1.le hq.ne'
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun x ↦ x ^ p) (f' := fun x ↦ p * x ^ (p - 1)) measurableSet_Ioo
    (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).hasDerivWithinAt)
    ((Real.strictMonoOn_rpow_Ici_of_exponent_pos hp0).injOn.mono
      fun x hx ↦ hx.1.le) (fun s ↦ 1 / √(1 - s ^ q))
  rw [himg] at h
  unfold arcConst
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo, h]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have h1 : (0 : ℝ) ≤ 1 - x := sub_nonneg.2 hx.2.le
  simp only [smul_eq_mul, hpow hx.1.le]
  rw [abs_of_pos (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 _)), Real.rpow_neg h1,
    ← Real.sqrt_eq_rpow, one_div, mul_assoc]

/-- The Beta integral `∫₀¹ x^(a-1) (1-x)^(-1/2) dx`. -/
private theorem integral_rpow_mul_rpow_neg_half {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (-(1 / 2) : ℝ) =
      Real.Gamma a * √π / Real.Gamma (a + 1 / 2) := by
  have h : betaIntegral a (1 / 2 : ℝ) =
      ((∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have h1 : (0 : ℝ) ≤ 1 - x := sub_nonneg.2 hx.2
    simp only [ofReal_mul, ofReal_cpow hx.1, ofReal_cpow h1]
    push_cast
    norm_num
  rw [betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by norm_num), ← ofReal_add,
    Gamma_ofReal, Gamma_ofReal, Gamma_ofReal, Real.Gamma_one_half_eq] at h
  exact_mod_cast h.symm

/-- `∫₀¹ (1 - s^q)^{-1/2} ds = √π Γ(1 + 1/q) / Γ(1/2 + 1/q)`. -/
theorem arcConst_eq_gamma {q : ℕ} (hq : 0 < q) :
    arcConst q = √π * Real.Gamma (1 + 1 / q) / Real.Gamma (1 / 2 + 1 / q) := by
  have hp : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hq)
  rw [arcConst_eq_integral_rpow hq, intervalIntegral.integral_const_mul,
    integral_rpow_mul_rpow_neg_half hp, one_div (q : ℝ), add_comm 1, Real.Gamma_add_one hp.ne',
    add_comm (1 / 2 : ℝ)]
  ring

/-- The integral for the square lattice. -/
theorem arcConst_four : arcConst 4 = Real.Gamma (1 / 4) ^ 2 / (4 * √(2 * π)) := by
  have h1 : Real.Gamma (1 + 1 / 4) = 1 / 4 * Real.Gamma (1 / 4) := by
    rw [add_comm, Real.Gamma_add_one (by norm_num)]
  have h2 := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show π * (1 / 4) = π / 4 by ring, Real.sin_pi_div_four,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h2
  have hG : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3 : Real.Gamma (3 / 4) = π / (√2 / 2) / Real.Gamma (1 / 4) := by
    rw [← h2, mul_div_cancel_left₀ _ hG]
  rw [arcConst_eq_gamma (by norm_num), Nat.cast_ofNat, h1,
    show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num, h3, Real.sqrt_mul zero_le_two]
  have hπ : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hπ0 : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp
  rw [hπ, Real.sq_sqrt zero_le_two]

/-- The integral for the triangular lattice. -/
theorem arcConst_six : arcConst 6 = Real.Gamma (1 / 3) ^ 3 / (2 ^ (7 / 3 : ℝ) * π) := by
  have h1 : Real.Gamma (1 + 1 / 6) = 1 / 6 * Real.Gamma (1 / 6) := by
    rw [add_comm, Real.Gamma_add_one (by norm_num)]
  have h2 := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h2
  have h4 := Real.Gamma_mul_Gamma_add_half (1 / 6)
  rw [show (1 : ℝ) / 6 + 1 / 2 = 2 / 3 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h4
  have hG : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3 : Real.Gamma (2 / 3) = π / (√3 / 2) / Real.Gamma (1 / 3) := by
    rw [← h2, mul_div_cancel_left₀ _ hG]
  have h5 : Real.Gamma (1 / 6) =
      Real.Gamma (1 / 3) * (2 : ℝ) ^ (2 / 3 : ℝ) * √π / Real.Gamma (2 / 3) := by
    rw [← h4, mul_div_cancel_right₀ _ hG2]
  set t : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) with ht
  have ht3 : t ^ 3 = 2 := by
    rw [ht, ← Real.rpow_mul_natCast zero_le_two]
    norm_num
  have ht2 : (2 : ℝ) ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [ht, ← Real.rpow_mul_natCast zero_le_two]
    norm_num
  have ht7 : (2 : ℝ) ^ (7 / 3 : ℝ) = t ^ 7 := by
    rw [ht, ← Real.rpow_mul_natCast zero_le_two]
    norm_num
  rw [arcConst_eq_gamma (by norm_num), Nat.cast_ofNat, h1,
    show (1 : ℝ) / 2 + 1 / 6 = 2 / 3 by norm_num, h5, ht2, ht7, h3]
  have hπ : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : t ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have : √3 ≠ 0 := (Real.sqrt_pos.2 three_pos).ne'
  have hπ0 : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  rw [hπ, h33, show t ^ 9 = (t ^ 3) ^ 3 by ring, ht3]
  ring

/-- The modulus of `σ` at the centre of a square, in terms of the Gamma function. -/
private theorem norm_sigma_square_gamma :
    ‖sigma squareLattice (center 4 1)‖ =
      2 * √π / Real.Gamma (1 / 4) ^ 2 * √2 * Real.exp (π / 4) := by
  have hG : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [norm_sigma_center_square, arcConst_four, Real.sqrt_mul zero_le_two]
  field_simp
  ring

/-- The modulus of `σ` at the centre of a triangle, in terms of the Gamma function. -/
private theorem norm_sigma_triangular_gamma :
    ‖sigma triangularLattice (center 6 triSide)‖ =
      2 * √2 * π / (3 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3) * Real.exp (π / (3 * √3)) := by
  have hG : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) three_ne_zero).1 ?_
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  set s : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) with hs
  have hs0 : s ≠ 0 := (Real.rpow_pos_of_pos three_pos _).ne'
  set t : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) with ht
  have : t ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have ht3 : t ^ 3 = 2 := by
    rw [ht, ← Real.rpow_mul_natCast zero_le_two]
    norm_num
  have ht7 : (2 : ℝ) ^ (7 / 3 : ℝ) = t ^ 7 := by
    rw [ht, ← Real.rpow_mul_natCast zero_le_two]
    norm_num
  have hexp : Real.exp (π / (3 * √3)) ^ 3 = Real.exp (π / √3) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [norm_sigma_center_triangular, arcConst_six, ht7, mul_pow, hexp, triSide, ← hs]
  have hπ0 : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  rw [show t ^ 21 = (t ^ 3) ^ 7 by ring, ht3]
  linear_combination (0 : ℝ) * h2

/-- The logarithm of the modulus of `σ` at the centre of a triangle. -/
private theorem log_sigma_triangular_gamma :
    Real.log (2 * √2 * π / (3 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3) *
        Real.exp (π / (3 * √3))) =
      Real.log (2 * √2 * π) - 1 / 4 * Real.log 3 - 3 * Real.log (Real.Gamma (1 / 3)) +
        π / (3 * √3) := by
  have : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : (0 : ℝ) < 3 ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos three_pos _
  have h2 : (0 : ℝ) < 2 * √2 * π := by positivity
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
    Real.log_div h2.ne' (by positivity), Real.log_mul h3.ne' (by positivity),
    Real.log_rpow three_pos, Real.log_pow]
  push_cast
  ring

/-- The value `σ(b_s)` of the proof of Theorem 2. -/
theorem sigma_center_square :
    sigma squareLattice ((1 + I) / 2) =
      (2 * √π / Real.Gamma (1 / 4) ^ 2 * √2 : ℝ) * exp ((1 + I) * π / 4) := by
  have h := IsParam.square.sigma_center
  rw [ofReal_one] at h
  change sigma squareLattice (center 4 1) =
    ‖sigma squareLattice (center 4 1)‖ * exp (π / (4 : ℕ) * I) at h
  rw [norm_sigma_square_gamma, center_four] at h
  rw [h, ofReal_mul _ (Real.exp _), ofReal_exp, mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- The value `σ(b_t)` of the proof of Theorem 2. -/
theorem sigma_center_triangular :
    sigma triangularLattice (1 / √3 * exp (π / 6 * I) * triSide) =
      (2 * √2 * π / (3 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3) * Real.exp (π / (3 * √3)) : ℝ) *
        exp (I * π / 6) := by
  have h := IsParam.triangular.sigma_center
  change sigma triangularLattice (center 6 triSide) =
    ‖sigma triangularLattice (center 6 triSide)‖ * exp (π / (6 : ℕ) * I) at h
  rw [norm_sigma_triangular_gamma] at h
  rw [← center_six, h]
  congr 2
  push_cast
  ring

/-- **Identities (4.32) and (4.35).** -/
theorem potential_center_square : potential squareLattice (center 4 1) = squareConst := by
  have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog : Real.log (2 * √π / Real.Gamma (1 / 4) ^ 2 * √2 * Real.exp (π / 4)) =
      Real.log (2 * √(2 * π)) - 2 * Real.log (Real.Gamma (1 / 4)) + π / 4 := by
    have h1 : (0 : ℝ) < 2 * √(2 * π) := by positivity
    rw [show 2 * √π / Real.Gamma (1 / 4) ^ 2 * √2 = 2 * √(2 * π) / Real.Gamma (1 / 4) ^ 2 by
        rw [Real.sqrt_mul zero_le_two]; ring,
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
      Real.log_div h1.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  rw [potential, norm_sigma_square_gamma, hlog, norm_center_four_sq, squareConst]
  have hπ := Real.pi_pos.ne'
  field_simp
  ring

/-- **Identities (4.34) and (4.36).** -/
theorem potential_center_triangular :
    potential triangularLattice (center 6 triSide) = triConst := by
  rw [potential, norm_sigma_triangular_gamma, log_sigma_triangular_gamma, norm_center_six_sq,
    triConst]
  have hπ := Real.pi_pos.ne'
  have h3 : √3 ≠ 0 := (Real.sqrt_pos.2 three_pos).ne'
  field_simp
  ring

/-- The constants of the triangular and of the hexagonal arrangement differ by `log 2 / (4π)`. -/
theorem hexConst_eq : hexConst = triConst - Real.log 2 / (4 * π) := by
  have : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have : (0 : ℝ) < 3 ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos three_pos _
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hA : 0 < Real.exp (π / (3 * √3)) * (2 * √2 * π) /
      (3 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3) := by positivity
  rw [hexConst, Real.log_mul h2.ne' hA.ne', Real.log_sqrt zero_le_two,
    show Real.exp (π / (3 * √3)) * (2 * √2 * π) / (3 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3) =
      2 * √2 * π / (3 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3) * Real.exp (π / (3 * √3)) by ring,
    log_sigma_triangular_gamma, triConst]
  have hπ := Real.pi_pos.ne'
  have h30 : √3 ≠ 0 := (Real.sqrt_pos.2 three_pos).ne'
  field_simp
  ring

end VoltageDrop
