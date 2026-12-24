/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Sums over a horizontal line of a lattice

Closed forms of `∑_n ((x + n)² + y²)^{-2}` and `∑_n ((x + n)² + y²)^{-3}`, `n ∈ ℤ`, when
`z = e^{2πi(x+iy)}` is real. With `τ = x + iy`, `u = 1/(τ + n)`, `v = 1/(τ̄ + n)`, the term is a
power of `u v = (v - u)/(τ - τ̄)`, and expanding it gives a combination of `u^j`, `v^j` and `v - u`.
The sums of `u²` and `u³` over `n` are given by the Lipschitz formula
(`EisensteinSeries.qExpansion_identity`), the sum of `v - u` by the series of the cotangent, and the
resulting series in `z` are summed in closed form. See `blueprint/F_numerics.md`.
-/

open Complex
open scoped Real ComplexConjugate Nat UpperHalfPlane

@[expose] public noncomputable section

namespace VoltageDrop

variable {τ : ℂ}

/-- `τ + n` does not vanish if `τ` is not real. -/
private theorem add_intCast_ne_zero (hτ : τ.im ≠ 0) (n : ℤ) : τ + n ≠ 0 := by
  intro h
  exact hτ (by simpa using congrArg Complex.im h)

/-- `∑_n (τ + n)^{-k}` converges for `k ≥ 2`. -/
private theorem summable_inv_pow_add (τ : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    Summable fun n : ℤ ↦ 1 / (τ + n) ^ k := by
  have h := EisensteinSeries.linear_right_summable τ 1 (k := k) (by exact_mod_cast hk)
  simpa [one_div] using h

/-- `∑ (v - u) = π (cot π τ̄ - cot π τ)` for `u = 1 / (τ + n)`, `v = 1 / (τ̄ + n)`. -/
private theorem hasSum_inv_conj_sub_inv (hτ : τ.im ≠ 0) :
    HasSum (fun n : ℤ ↦ 1 / (conj τ + n) - 1 / (τ + n))
      (π * cot (π * conj τ) - π * cot (π * τ)) := by
  have hτ' : (conj τ).im ≠ 0 := by simpa using hτ
  have hC {x : ℂ} (hx : x.im ≠ 0) : x ∈ Complex.integerComplement := by
    rintro ⟨n, rfl⟩
    exact hx (by simp)
  have hs : Summable fun n : ℤ ↦ 1 / (conj τ + n) - 1 / (τ + n) := by
    have h2 (t : ℂ) : Summable fun n : ℤ ↦ ‖1 / (t + n)‖ ^ 2 := by
      simpa only [norm_div, norm_one, norm_pow, div_pow, one_pow] using
        (summable_inv_pow_add t le_rfl).norm
    refine Summable.of_norm_bounded (((h2 τ).add (h2 (conj τ))).mul_left ‖conj τ - τ‖)
      fun n ↦ ?_
    have e : 1 / (conj τ + n) - 1 / (τ + n) =
        -(conj τ - τ) * (1 / (conj τ + n) * (1 / (τ + n))) := by
      have := add_intCast_ne_zero hτ n
      have := add_intCast_ne_zero hτ' n
      field_simp
      ring
    rw [e, norm_mul, norm_neg, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (‖1 / (τ + n)‖ - ‖1 / (conj τ + n)‖),
      norm_nonneg (1 / (τ + n)), norm_nonneg (1 / (conj τ + n))]
  have hcot (t : ℂ) (ht : t.im ≠ 0) :
      HasSum (cotTerm t) (π * cot (π * t) - 1 / t) := by
    rw [cot_series_rep' (hC ht)]
    exact (summable_cotTerm (hC ht)).hasSum
  set f : ℤ → ℂ := fun n ↦ 1 / (conj τ + n) - 1 / (τ + n) with hf
  have h1 : HasSum (fun n : ℕ ↦ f (n + 1) + f (-(n + 1 : ℤ)))
      (π * cot (π * conj τ) - 1 / conj τ - (π * cot (π * τ) - 1 / τ)) := by
    refine ((hcot _ hτ').sub (hcot _ hτ)).congr_fun fun n ↦ ?_
    simp only [hf, cotTerm]
    push_cast
    ring
  have hn : Summable fun n : ℕ ↦ f n := hs.comp_injective Nat.cast_injective
  have hp : Summable fun n : ℕ ↦ f (n + 1 : ℕ) := (summable_nat_add_iff 1).2 hn
  have hm : Summable fun n : ℕ ↦ f (-(n + 1 : ℤ)) :=
    hs.comp_injective (i := fun n : ℕ ↦ -(n + 1 : ℤ)) fun a b h ↦ by simpa using h
  refine hs.hasSum_iff.2 ?_
  have h3 := tsum_of_nat_of_neg_add_one (f := f) hn hm
  rw [hn.tsum_eq_zero_add, add_assoc, ← hp.tsum_add hm] at h3
  push_cast at h3
  rw [h3, h1.tsum_eq]
  simp only [hf, Int.cast_zero, add_zero]
  ring

section Real

variable {x y z : ℝ}

/-- A real `z = e^{2πi(x+iy)}` with `y > 0` has modulus smaller than `1`. -/
private theorem norm_lt_one_of_exp (hy : 0 < y) (h : cexp (2 * π * I * (x + y * I)) = z) :
    ‖z‖ < 1 := by
  rw [← Complex.norm_real, ← h, Complex.norm_exp, Real.exp_lt_one_iff]
  have : (2 * π * I * (x + y * I)).re = -(2 * π * y) := by simp [Complex.mul_re, Complex.mul_im]
  rw [this, neg_lt_zero]
  positivity

/-- The sums of `u`, `u²`, `u³` over the line, and of `v - u`. -/
private theorem line_sums (hy : 0 < y) (h : cexp (2 * π * I * (x + y * I)) = z) :
    let τ : ℂ := x + y * I
    HasSum (fun n : ℤ ↦ 1 / (conj τ + n) - 1 / (τ + n))
        (2 * (π : ℂ) * I * (1 + 2 * ((z / (1 - z) : ℝ) : ℂ))) ∧
      HasSum (fun n : ℤ ↦ (1 / (τ + n)) ^ 2)
        (-(4 * (π : ℂ) ^ 2) * ((z / (1 - z) ^ 2 : ℝ) : ℂ)) ∧
      HasSum (fun n : ℤ ↦ (1 / (τ + n)) ^ 3)
        (4 * (π : ℂ) ^ 3 * I * ((z * (1 + z) / (1 - z) ^ 3 : ℝ) : ℂ)) := by
  intro τ
  have hτ : 0 < τ.im := by simpa [τ] using hy
  have hz := norm_lt_one_of_exp hy h
  have hz' : ‖(z : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have hexp : cexp (2 * π * I * τ) = z := h
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    intro h0
    rw [← sub_eq_zero.1 h0, norm_one] at hz'
    exact lt_irrefl _ hz'
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have hcot := pi_mul_cot_pi_q_exp ⟨τ, hτ⟩
    change (π : ℂ) * cot (π * τ) = π * I - 2 * π * I * ∑' n : ℕ, cexp (2 * π * I * τ) ^ n at hcot
    rw [hexp, tsum_geometric_of_norm_lt_one hz'] at hcot
    have hcot' : (π : ℂ) * cot (π * conj τ) = conj ((π : ℂ) * cot (π * τ)) := by
      rw [map_mul, conj_ofReal, ← cot_conj, map_mul, conj_ofReal]
    convert hasSum_inv_conj_sub_inv hτ.ne' using 1
    rw [hcot', hcot]
    simp only [map_sub, map_mul, map_inv₀, map_one, map_ofNat, conj_ofReal, conj_I]
    push_cast
    field_simp
    ring
  · have hL := EisensteinSeries.qExpansion_identity (k := 1) le_rfl ⟨τ, hτ⟩
    change ∑' n : ℤ, 1 / (τ + n) ^ 2 = (-2 * π * I) ^ 2 / (1 ! : ℂ) *
      ∑' n : ℕ, (n : ℂ) ^ 1 * cexp (2 * π * I * τ) ^ n at hL
    simp only [hexp, pow_one] at hL
    rw [(hasSum_coe_mul_geometric_of_norm_lt_one hz').tsum_eq] at hL
    simp only [div_pow, one_pow]
    refine (summable_inv_pow_add τ le_rfl).hasSum_iff.2 (hL.trans ?_)
    push_cast [Nat.factorial]
    rw [mul_pow, mul_pow, I_sq]
    ring
  · have hL := EisensteinSeries.qExpansion_identity (k := 2) one_le_two ⟨τ, hτ⟩
    change ∑' n : ℤ, 1 / (τ + n) ^ 3 = (-2 * π * I) ^ 3 / (2 ! : ℂ) *
      ∑' n : ℕ, (n : ℂ) ^ 2 * cexp (2 * π * I * τ) ^ n at hL
    simp only [hexp] at hL
    rw [(hasSum_sq_mul_geometric_of_norm_lt_one hz').tsum_eq] at hL
    simp only [div_pow, one_pow]
    refine (summable_inv_pow_add τ (by norm_num)).hasSum_iff.2 (hL.trans ?_)
    push_cast [Nat.factorial]
    rw [mul_pow, mul_pow, hI3]
    ring

/-- The product of `1/a` and `1/b` is `(1/b - 1/a) / (a - b)`. -/
private theorem partial_fractions {a b u v D : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hD : D ≠ 0)
    (hab : a - b = D) (hu : u = 1 / a) (hv : v = 1 / b) :
    u * v = (v - u) / D := by
  subst hu hv
  rw [eq_div_iff hD, ← hab]
  field_simp

/-- `((x + n)² + y²)^{-1} = u v`. -/
private theorem ofReal_line (x y : ℝ) (n : ℤ) :
    ((1 / ((x + n) ^ 2 + y ^ 2) : ℝ) : ℂ) =
      1 / (((x + y * I : ℂ)) + n) * (1 / (conj (x + y * I : ℂ) + n)) := by
  rw [one_div_mul_one_div]
  push_cast
  congr 1
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  linear_combination ((y : ℂ) ^ 2) * I_sq

/-- The sum of `((x + n)² + y²)^{-2}` over `n ∈ ℤ`. -/
theorem hasSum_line_two (hy : 0 < y) (h : cexp (2 * π * I * (x + y * I)) = z) :
    HasSum (fun n : ℤ ↦ 1 / ((x + n) ^ 2 + y ^ 2) ^ 2)
      (π / (2 * y ^ 3) + π / y ^ 3 * (z / (1 - z) + 2 * π * y * (z / (1 - z) ^ 2))) := by
  obtain ⟨h1, h2, -⟩ := line_sums hy h
  set τ : ℂ := x + y * I with hτ
  have hτim : τ.im = y := by simp [hτ]
  have hD : τ - conj τ = 2 * y * I := by rw [sub_conj, hτim]; push_cast; ring
  have hD0 : (2 * y * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hy.ne')) I_ne_zero
  have hsum := ((h2.add (Complex.hasSum_conj'.2 h2)).div_const ((2 * y * I) ^ 2)).sub
    (h1.mul_left (2 / (2 * y * I) ^ 3))
  rw [← Complex.hasSum_ofReal]
  have hfun (n : ℤ) : (((1 / ((x + n) ^ 2 + y ^ 2) ^ 2 : ℝ)) : ℂ) =
      ((1 / (τ + n)) ^ 2 + conj ((1 / (τ + n)) ^ 2)) / (2 * y * I) ^ 2 -
        2 / (2 * y * I) ^ 3 * (1 / (conj τ + n) - 1 / (τ + n)) := by
    have ha : τ + n ≠ 0 := add_intCast_ne_zero (by rw [hτim]; exact hy.ne') n
    have hb : conj τ + n ≠ 0 :=
      add_intCast_ne_zero (by rw [conj_im, hτim]; exact neg_ne_zero.2 hy.ne') n
    have hc : conj (1 / (τ + n)) = 1 / (conj τ + n) := by simp
    have huv := partial_fractions (u := 1 / (τ + n)) (v := 1 / (conj τ + n)) ha hb hD0
      (by rw [← hD]; ring) rfl rfl
    rw [map_pow, hc, show (1 / ((x + n) ^ 2 + y ^ 2) ^ 2 : ℝ) =
      (1 / ((x + n) ^ 2 + y ^ 2)) ^ 2 by rw [div_pow, one_pow], ofReal_pow, ofReal_line, ← hτ]
    generalize 1 / (τ + n) = u at huv ⊢
    generalize 1 / (conj τ + n) = v at huv ⊢
    have key : (u * v) ^ 2 * (2 * y * I) ^ 2 = u ^ 2 + v ^ 2 - 2 * (u * v) := by
      have : u * v * (2 * y * I) = v - u := by rw [huv, div_mul_cancel₀ _ hD0]
      linear_combination (u * v * (2 * y * I) + (v - u)) * this
    rw [huv] at key ⊢
    generalize (2 * y * I : ℂ) = D at key hD0 ⊢
    field_simp at key ⊢
    linear_combination key
  convert hsum.congr_fun hfun using 1
  simp only [map_mul, map_neg, map_pow, map_ofNat, conj_ofReal]
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    have := norm_lt_one_of_exp hy h
    rw [Real.norm_eq_abs, abs_lt] at this
    exact_mod_cast (sub_pos.2 this.2).ne'
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
  push_cast
  simp only [mul_pow, I_sq, hI3]
  field_simp
  ring

/-- The sum of `((x + n)² + y²)^{-3}` over `n ∈ ℤ`. -/
theorem hasSum_line_three (hy : 0 < y) (h : cexp (2 * π * I * (x + y * I)) = z) :
    HasSum (fun n : ℤ ↦ 1 / ((x + n) ^ 2 + y ^ 2) ^ 3)
      (3 * π / (8 * y ^ 5) + 3 * π / (4 * y ^ 5) *
        (z / (1 - z) + 2 * π * y * (z / (1 - z) ^ 2) +
          (2 * π * y) ^ 2 / 3 * (z * (1 + z) / (1 - z) ^ 3))) := by
  obtain ⟨h1, h2, h3⟩ := line_sums hy h
  set τ : ℂ := x + y * I with hτ
  have hτim : τ.im = y := by simp [hτ]
  have hD : τ - conj τ = 2 * y * I := by rw [sub_conj, hτim]; push_cast; ring
  have hD0 : (2 * y * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hy.ne')) I_ne_zero
  have hsum := ((((Complex.hasSum_conj'.2 h3).sub h3).div_const ((2 * y * I) ^ 3)).sub
    ((h2.add (Complex.hasSum_conj'.2 h2)).mul_left (3 / (2 * y * I) ^ 4))).add
      (h1.mul_left (6 / (2 * y * I) ^ 5))
  rw [← Complex.hasSum_ofReal]
  have hfun (n : ℤ) : (((1 / ((x + n) ^ 2 + y ^ 2) ^ 3 : ℝ)) : ℂ) =
      (conj ((1 / (τ + n)) ^ 3) - (1 / (τ + n)) ^ 3) / (2 * y * I) ^ 3 -
        3 / (2 * y * I) ^ 4 * ((1 / (τ + n)) ^ 2 + conj ((1 / (τ + n)) ^ 2)) +
        6 / (2 * y * I) ^ 5 * (1 / (conj τ + n) - 1 / (τ + n)) := by
    have ha : τ + n ≠ 0 := add_intCast_ne_zero (by rw [hτim]; exact hy.ne') n
    have hb : conj τ + n ≠ 0 :=
      add_intCast_ne_zero (by rw [conj_im, hτim]; exact neg_ne_zero.2 hy.ne') n
    have hc : conj (1 / (τ + n)) = 1 / (conj τ + n) := by simp
    have huv := partial_fractions (u := 1 / (τ + n)) (v := 1 / (conj τ + n)) ha hb hD0
      (by rw [← hD]; ring) rfl rfl
    rw [map_pow, map_pow, hc, show (1 / ((x + n) ^ 2 + y ^ 2) ^ 3 : ℝ) =
      (1 / ((x + n) ^ 2 + y ^ 2)) ^ 3 by rw [div_pow, one_pow], ofReal_pow, ofReal_line, ← hτ]
    generalize 1 / (τ + n) = u at huv ⊢
    generalize 1 / (conj τ + n) = v at huv ⊢
    have this : u * v * (2 * y * I) = v - u := by rw [huv, div_mul_cancel₀ _ hD0]
    generalize (2 * y * I : ℂ) = D at this huv hD0 ⊢
    have key : (u * v) ^ 3 * D ^ 5 =
        (v ^ 3 - u ^ 3) * D ^ 2 - 3 * (u ^ 2 + v ^ 2) * D + 6 * (v - u) := by
      have e1 : (u * v * D) ^ 3 = (v - u) ^ 3 := by rw [this]
      have e2 : u * v * (v - u) * D ^ 2 = (v - u) ^ 2 * D := by rw [← this]; ring
      linear_combination D ^ 2 * e1 - 3 * e2 + 6 * this
    field_simp
    linear_combination key
  convert hsum.congr_fun hfun using 1
  simp only [map_mul, map_neg, map_pow, map_ofNat, conj_ofReal, conj_I]
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    have := norm_lt_one_of_exp hy h
    rw [Real.norm_eq_abs, abs_lt] at this
    exact_mod_cast (sub_pos.2 this.2).ne'
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
  have hI4 : I ^ 4 = 1 := I_pow_four
  have hI5 : I ^ 5 = I := by rw [pow_succ, hI4, one_mul]
  push_cast
  simp only [mul_pow, hI3, hI4, hI5]
  field_simp
  ring

end Real

end VoltageDrop
