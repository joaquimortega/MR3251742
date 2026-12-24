/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Values.HalfPeriod

/-!
# Rigorous bounds for the integrals `arcConst 4` and `arcConst 6`

The involution `y ↦ √((1 - y²) / (1 + k y²))` (`k = 1` for `q = 4`, `k = 2` for `q = 6`) shows that
`∫₀¹ (1 - s^q)^{-1/2} ds = 2 ∫₀^c`, `c` its fixed point: the sum of the primitive at `y` and at the
image of `y` has derivative zero. On `[0, c]` the binomial series of `(1 - t)^{-1/2}`, `t = s^q`, is
truncated (after `16` terms for `q = 4` and `11` terms for `q = 6`), with a geometric bound for the
rest, and the polynomial is integrated. See `blueprint/F_numerics.md`.
-/

open Set MeasureTheory intervalIntegral
open scoped Real

@[expose] public noncomputable section

namespace VoltageDrop

/-! ## The truncated binomial series -/

/-- The coefficient `binom(2k, k) / 4^k` of the series of `(1 - t)^{-1/2}`. -/
private def binomCoeff (k : ℕ) : ℝ := k.centralBinom / 4 ^ k

/-- The recursion `(k + 1) a_{k+1} = (k + 1/2) a_k` of the coefficients. -/
private theorem binomCoeff_succ (k : ℕ) :
    (k + 1 : ℝ) * binomCoeff (k + 1) = (k + 1 / 2) * binomCoeff k := by
  have h : ((k + 1 : ℕ) : ℝ) * ((k + 1).centralBinom : ℝ) =
      2 * (2 * k + 1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  push_cast at h
  rw [binomCoeff, binomCoeff, pow_succ]
  field_simp
  linear_combination 2 * h

/-- The coefficients of the binomial series are nonnegative. -/
private theorem binomCoeff_nonneg (k : ℕ) : 0 ≤ binomCoeff k := by
  unfold binomCoeff; positivity

/-- The Taylor polynomial of degree `n` of `(1 - t)^{-1/2}`. -/
private def binomPoly (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range (n + 1), binomCoeff k * t ^ k

/-- The derivative of `binomPoly n`. -/
private def binomPolyDeriv (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), binomCoeff k * (k * t ^ (k - 1))

/-- The derivative of `binomPoly n` is `binomPolyDeriv n`. -/
private theorem hasDerivAt_binomPoly (n : ℕ) (t : ℝ) :
    HasDerivAt (binomPoly n) (binomPolyDeriv n t) t :=
  HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k t).const_mul _

/-- `P_n` solves the equation `P' (1 - t) = P / 2` of `(1 - t)^{-1/2}` up to one term. -/
private theorem binomPoly_ode (n : ℕ) (t : ℝ) :
    binomPolyDeriv n t * (1 - t) - binomPoly n t / 2 =
      -((n + 1) * binomCoeff (n + 1) * t ^ n) := by
  induction n with
  | zero =>
    norm_num [binomPolyDeriv, binomPoly, binomCoeff, Nat.centralBinom_eq_two_mul_choose]
  | succ n ih =>
    have hD : binomPolyDeriv (n + 1) t =
        binomPolyDeriv n t + binomCoeff (n + 1) * ((n + 1 : ℕ) * t ^ n) := by
      rw [binomPolyDeriv, Finset.sum_range_succ, ← binomPolyDeriv, Nat.add_sub_cancel]
    have hP : binomPoly (n + 1) t = binomPoly n t + binomCoeff (n + 1) * t ^ (n + 1) := by
      rw [binomPoly, Finset.sum_range_succ, ← binomPoly]
    have h := binomCoeff_succ (n + 1)
    push_cast at h
    rw [hD, hP, pow_succ]
    push_cast
    linear_combination ih + t ^ n * t * h

/-- The derivative of `(1 - t)^{-1/2}`. -/
private theorem hasDerivAt_inv_sqrt {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t : ℝ ↦ (√(1 - t))⁻¹) (1 / (2 * √(1 - t) ^ 3)) t := by
  have h1 : (0 : ℝ) < 1 - t := sub_pos.2 ht
  have h := (((hasDerivAt_id t).const_sub 1).sqrt h1.ne').inv (Real.sqrt_pos.2 h1).ne'
  refine h.congr_deriv ?_
  simp only [id]
  have := (Real.sqrt_pos.2 h1).ne'
  field_simp

/-- The derivative of `P_n(t) √(1 - t)`, which is nonpositive for `t ≥ 0`. -/
private theorem hasDerivAt_binomPoly_mul_sqrt (n : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t ↦ binomPoly n t * √(1 - t))
      (-((n + 1) * binomCoeff (n + 1) * t ^ n) / √(1 - t)) t := by
  have h1 : (0 : ℝ) < 1 - t := sub_pos.2 ht
  have h := (hasDerivAt_binomPoly n t).mul (((hasDerivAt_id t).const_sub 1).sqrt h1.ne')
  refine h.congr_deriv ?_
  have h0 := (Real.sqrt_pos.2 h1).ne'
  have h2 : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1.le
  rw [← binomPoly_ode]
  simp only [id]
  field_simp
  rw [h2]
  ring

/-- The two-sided bound of `(1 - t)^{-1/2}` by its Taylor polynomial. -/
private theorem binomPoly_bounds (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    binomPoly n t ≤ (√(1 - t))⁻¹ ∧
      (√(1 - t))⁻¹ ≤ binomPoly n t + binomCoeff (n + 1) * t ^ (n + 1) / (1 - t) := by
  have hlt {x : ℝ} (hx : x ∈ Icc 0 t) : x < 1 := hx.2.trans_lt h1
  have hzero : binomPoly n 0 = 1 := by
    simp [binomPoly, Finset.sum_range_succ', binomCoeff]
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (sub_pos.2 h1)
  have hsq : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (sub_pos.2 h1).le
  set g : ℝ → ℝ := fun x ↦ binomPoly n x * √(1 - x) with hg
  set r : ℝ → ℝ := fun x ↦ binomCoeff (n + 1) * x ^ (n + 1) * (√(1 - x))⁻¹ with hr
  have hgd : ∀ x ∈ Icc 0 t, HasDerivAt g
      (-((n + 1) * binomCoeff (n + 1) * x ^ n) / √(1 - x)) x :=
    fun x hx ↦ hasDerivAt_binomPoly_mul_sqrt n (hlt hx)
  have hrd : ∀ x ∈ Icc 0 t, HasDerivAt r
      (binomCoeff (n + 1) * ((n + 1 : ℕ) * x ^ n) * (√(1 - x))⁻¹ +
        binomCoeff (n + 1) * x ^ (n + 1) * (1 / (2 * √(1 - x) ^ 3))) x := by
    intro x hx
    exact ((hasDerivAt_pow (n + 1) x).const_mul _).mul (hasDerivAt_inv_sqrt (hlt hx))
  have hg0 : g 0 = 1 := by simp [hg, hzero]
  have hr0 : r 0 = 0 := by simp [hr]
  have hanti : AntitoneOn g (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun x hx ↦ (hgd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hgd x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx
    have := binomCoeff_nonneg (n + 1)
    have : 0 ≤ x := hx'.1
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (Real.sqrt_nonneg _)
  have hmono : MonotoneOn (g + r) (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun x hx ↦ ((hgd x hx).add (hrd x hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hgd x (interior_subset hx)).add
        (hrd x (interior_subset hx))).hasDerivWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx
    have := binomCoeff_nonneg (n + 1)
    have : 0 ≤ x := hx'.1
    have : 0 < √(1 - x) := Real.sqrt_pos.2 (sub_pos.2 (hlt hx'))
    have e : -((n + 1) * binomCoeff (n + 1) * x ^ n) / √(1 - x) +
        (binomCoeff (n + 1) * ((n + 1 : ℕ) * x ^ n) * (√(1 - x))⁻¹ +
          binomCoeff (n + 1) * x ^ (n + 1) * (1 / (2 * √(1 - x) ^ 3))) =
        binomCoeff (n + 1) * x ^ (n + 1) * (1 / (2 * √(1 - x) ^ 3)) := by
      push_cast
      ring
    rw [e]
    positivity
  have hmem0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, h0⟩
  have hmemt : t ∈ Icc 0 t := ⟨h0, le_rfl⟩
  constructor
  · have h := hanti hmem0 hmemt h0
    rw [hg0] at h
    rw [← one_div, le_div_iff₀ hs]
    exact h
  · have h := hmono hmem0 hmemt h0
    simp only [Pi.add_apply, hg0, hr0, add_zero] at h
    have e : binomPoly n t + binomCoeff (n + 1) * t ^ (n + 1) / (1 - t) =
        (g t + r t) / √(1 - t) := by
      simp only [hg, hr]
      rw [← hsq, Real.sqrt_sq hs.le]
      field_simp
    rw [e, ← one_div]
    exact div_le_div_of_nonneg_right h hs.le

/-! ## The involution of `[0, 1]` -/

/-- The integrand of `arcConst q`. -/
private def arcFun (q : ℕ) (s : ℝ) : ℝ := 1 / √(1 - s ^ q)

/-- The integrand is measurable. -/
private theorem measurable_arcFun (q : ℕ) : Measurable (arcFun q) :=
  (by fun_prop : Measurable fun s : ℝ ↦ 1 / √(1 - s ^ q))

/-- The integrand is integrable on `[0, 1]`: it is at most `(1 - s)^{-1/2}`. -/
private theorem intervalIntegrable_arcFun {q : ℕ} (hq : q ≠ 0) :
    IntervalIntegrable (arcFun q) volume 0 1 := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    have := (intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
    simpa using this.symm
  refine h1.mono_fun' ?_ ?_
  · exact (measurable_arcFun q).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs ↦ ?_)
    have h2 : (0 : ℝ) < 1 - s := sub_pos.2 hs.2
    have h3 : s ^ q ≤ s := pow_le_of_le_one hs.1.le hs.2.le hq
    change ‖1 / √(1 - s ^ q)‖ ≤ (1 - s) ^ (-(1 / 2) : ℝ)
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h2.le,
      ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.2 h2) (Real.sqrt_le_sqrt (by linarith))

/-- The integrand is continuous on `[0, 1)`. -/
private theorem continuousAt_arcFun {q : ℕ} (hq : q ≠ 0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    ContinuousAt (arcFun q) s := by
  have : 0 < 1 - s ^ q := sub_pos.2 (pow_lt_one₀ h0 h1 hq)
  exact continuousAt_const.div (by fun_prop) (Real.sqrt_pos.2 this).ne'

/-- The fundamental theorem of calculus for the integrand on `(0, 1)`. -/
private theorem hasDerivAt_primitive_arcFun {q : ℕ} (hq : q ≠ 0) {y : ℝ} (h0 : 0 < y)
    (h1 : y < 1) : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, arcFun q s) (arcFun q y) y := by
  refine integral_hasDerivAt_right ?_ ?_ (continuousAt_arcFun hq h0.le h1)
  · refine (intervalIntegrable_arcFun hq).mono_set ?_
    rw [uIcc_of_le h0.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right h1.le
  · exact (measurable_arcFun q).stronglyMeasurable.stronglyMeasurableAtFilter

/-- If `φ` is a decreasing involution-like map of `[0, 1]` with `dφ / f = -dy / f`, then the
integral over `[0, 1]` is twice the integral up to the fixed point. -/
private theorem arcConst_eq_two_mul {q : ℕ} (hq : q ≠ 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {φ φ' : ℝ → ℝ} (hφc : Continuous φ) (hφ0 : φ 0 = 1) (hfix : φ c = c)
    (hmaps : ∀ y ∈ Icc 0 c, φ y ∈ Icc 0 1) (hmaps' : ∀ y ∈ Ioo 0 c, φ y ∈ Ioo 0 1)
    (hd : ∀ y ∈ Ioo 0 c, HasDerivAt φ (φ' y) y)
    (heq : ∀ y ∈ Ioo 0 c, arcFun q (φ y) * φ' y = -arcFun q y) :
    arcConst q = 2 * ∫ s in (0 : ℝ)..c, arcFun q s := by
  set Φ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, arcFun q s
  have hΦc : ContinuousOn Φ (Icc 0 1) := by
    have := continuousOn_primitive_interval' (intervalIntegrable_arcFun hq) left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at this
  set F : ℝ → ℝ := fun y ↦ Φ y + Φ (φ y) with hF
  have hFc : ContinuousOn F (Icc 0 c) :=
    (hΦc.mono (Icc_subset_Icc_right hc1.le)).add (hΦc.comp hφc.continuousOn hmaps)
  have hFd : ∀ y ∈ Ioo 0 c, HasDerivAt F 0 y := by
    intro y hy
    have h1 := hasDerivAt_primitive_arcFun hq hy.1 (hy.2.trans hc1)
    have h2 := (hasDerivAt_primitive_arcFun hq (hmaps' y hy).1 (hmaps' y hy).2).comp y (hd y hy)
    refine (h1.add h2).congr_deriv ?_
    rw [heq y hy, add_neg_cancel]
  obtain ⟨y, -, hy⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hc0 hFc hFd
  have hFF : F c = F 0 := by
    have h := hy.symm
    rw [div_eq_zero_iff, sub_zero] at h
    exact sub_eq_zero.1 (h.resolve_right hc0.ne')
  have h0 : Φ 0 = 0 := integral_same
  simp only [hF, hfix, hφ0, h0, zero_add] at hFF
  rw [show arcConst q = Φ 1 from rfl, ← hFF, two_mul]

/-- The substitution `y ↦ √((1 - y²) / (1 + k y²))`. -/
private def arcInv (k y : ℝ) : ℝ := √((1 - y ^ 2) / (1 + k * y ^ 2))

/-- `∫₀¹ = 2 ∫₀^c` if the substitution `arcInv k` has the fixed point `c` and transforms
`1 - y^q` as stated. -/
private theorem arcConst_eq_two_mul_arcInv {q : ℕ} (hq : q ≠ 0) {k c : ℝ} (hk : 0 ≤ k)
    (hc0 : 0 < c) (hc1 : c < 1) (hfix : (1 - c ^ 2) / (1 + k * c ^ 2) = c ^ 2)
    (heq : ∀ y ∈ Ioo (0 : ℝ) 1, 1 - arcInv k y ^ q =
      (y * (1 + k) / ((1 + k * y ^ 2) ^ 2 * arcInv k y)) ^ 2 * (1 - y ^ q)) :
    arcConst q = 2 * ∫ s in (0 : ℝ)..c, arcFun q s := by
  have hden (y : ℝ) : 0 < 1 + k * y ^ 2 := by positivity
  have hpos {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < (1 - y ^ 2) / (1 + k * y ^ 2) :=
    div_pos (sub_pos.2 (pow_lt_one₀ hy.1.le hy.2 two_ne_zero)) (hden y)
  have hlt {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : (1 - y ^ 2) / (1 + k * y ^ 2) < 1 := by
    rw [div_lt_one (hden y)]
    have : 0 < y ^ 2 := pow_pos hy.1 2
    nlinarith [mul_nonneg hk this.le]
  refine arcConst_eq_two_mul hq hc0 hc1 (φ := arcInv k)
    (φ' := fun y ↦ -(y * (1 + k) / ((1 + k * y ^ 2) ^ 2 * arcInv k y)))
    ?_ (by simp [arcInv]) (by rw [arcInv, hfix, Real.sqrt_sq hc0.le]) ?_ ?_ ?_ ?_
  · exact Real.continuous_sqrt.comp
      (Continuous.div (by fun_prop) (by fun_prop) fun y ↦ (hden y).ne')
  · intro y _
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 ?_⟩
    rw [div_le_one (hden y)]
    nlinarith [mul_nonneg hk (sq_nonneg y), sq_nonneg y]
  · intro y hy
    have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hc1⟩
    exact ⟨Real.sqrt_pos.2 (hpos hy1),
      (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hlt hy1)⟩
  · intro y hy
    have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hc1⟩
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 + k * y ^ 2) (k * (2 * y)) y := by
      simpa using ((hasDerivAt_pow 2 y).const_mul k).const_add 1
    have h := (h1.div h2 (hden y).ne').sqrt (hpos hy1).ne'
    refine h.congr_deriv ?_
    have h3 : arcInv k y ≠ 0 := (Real.sqrt_pos.2 (hpos hy1)).ne'
    have := (hden y).ne'
    change _ / (2 * arcInv k y) = _
    field_simp
    ring
  · intro y hy
    have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hc1⟩
    have h3 : 0 < arcInv k y := Real.sqrt_pos.2 (hpos hy1)
    have h4 : 0 < y * (1 + k) / ((1 + k * y ^ 2) ^ 2 * arcInv k y) := by
      have := hden y
      have := hy1.1
      positivity
    have h5 : 0 < 1 - y ^ q := sub_pos.2 (pow_lt_one₀ hy1.1.le hy1.2 hq)
    rw [arcFun, arcFun, heq y hy1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h4.le]
    have := (Real.sqrt_pos.2 h5).ne'
    have := h4.ne'
    field_simp
    rw [div_self hy1.1.ne']

/-- The square of `arcInv k y`. -/
private theorem arcInv_sq {k y : ℝ} (hk : 0 ≤ k) (hy : y ∈ Ioo (0 : ℝ) 1) :
    arcInv k y ^ 2 = (1 - y ^ 2) / (1 + k * y ^ 2) :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.2 (pow_le_one₀ hy.1.le hy.2.le)) (by positivity))

/-- `arcInv k y` does not vanish on `(0, 1)`. -/
private theorem arcInv_ne_zero {k y : ℝ} (hk : 0 ≤ k) (hy : y ∈ Ioo (0 : ℝ) 1) :
    arcInv k y ≠ 0 :=
  (Real.sqrt_pos.2 (div_pos (sub_pos.2 (pow_lt_one₀ hy.1.le hy.2 two_ne_zero))
    (by positivity))).ne'

/-- `arcConst 4` is twice the integral up to `c = √(√2 - 1)`. -/
private theorem arcConst_four_eq_two_mul {c : ℝ} (hc0 : 0 < c) (hc : c ^ 2 = √2 - 1) :
    arcConst 4 = 2 * ∫ s in (0 : ℝ)..c, arcFun 4 s := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have hc1 : c < 1 := by nlinarith
  refine arcConst_eq_two_mul_arcInv (k := 1) (by norm_num) zero_le_one hc0 hc1 ?_ fun y hy ↦ ?_
  · rw [div_eq_iff (by positivity), one_mul, hc]
    linear_combination -h2
  · have h := arcInv_sq zero_le_one hy
    have h0 := arcInv_ne_zero zero_le_one hy
    rw [one_mul] at h
    have : (1 + y ^ 2) ≠ 0 := by positivity
    rw [show arcInv 1 y ^ 4 = (arcInv 1 y ^ 2) ^ 2 by ring, div_pow, mul_pow, mul_pow, h,
      one_mul]
    have : 1 - y ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_one₀ hy.1.le hy.2 two_ne_zero)).ne'
    field_simp
    ring

/-- `arcConst 6` is twice the integral up to `c = √((√3 - 1) / 2)`. -/
private theorem arcConst_six_eq_two_mul {c : ℝ} (hc0 : 0 < c) (hc : c ^ 2 = (√3 - 1) / 2) :
    arcConst 6 = 2 * ∫ s in (0 : ℝ)..c, arcFun 6 s := by
  have h2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have hc1 : c < 1 := by nlinarith
  refine arcConst_eq_two_mul_arcInv (k := 2) (by norm_num) zero_le_two hc0 hc1 ?_ fun y hy ↦ ?_
  · rw [div_eq_iff (by positivity), hc]
    linear_combination (-1 / 2 : ℝ) * h2
  · have h := arcInv_sq zero_le_two hy
    have := arcInv_ne_zero zero_le_two hy
    have : (1 + 2 * y ^ 2) ≠ 0 := by positivity
    rw [show arcInv 2 y ^ 6 = (arcInv 2 y ^ 2) ^ 3 by ring, div_pow, mul_pow, mul_pow, h]
    have : 1 - y ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_one₀ hy.1.le hy.2 two_ne_zero)).ne'
    field_simp
    ring

/-! ## The bounds -/

/-- The integral of `P_n(s^q)` over `[0, c]`. -/
private theorem integral_binomPoly (q n : ℕ) (c : ℝ) :
    ∫ s in (0 : ℝ)..c, binomPoly n (s ^ q) =
      c * ∑ k ∈ Finset.range (n + 1), binomCoeff k * (c ^ q) ^ k / (q * k + 1) := by
  unfold binomPoly
  rw [integral_finsetSum fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [← pow_mul]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
    pow_succ]
  push_cast
  ring

/-- The bounds of `∫₀^c (1 - s^q)^{-1/2}` given by the truncated series. -/
private theorem integral_arcFun_bounds {q n : ℕ} (hq : q ≠ 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    c * ∑ k ∈ Finset.range (n + 1), binomCoeff k * (c ^ q) ^ k / (q * k + 1) ≤
        ∫ s in (0 : ℝ)..c, arcFun q s ∧
      ∫ s in (0 : ℝ)..c, arcFun q s ≤
        c * (∑ k ∈ Finset.range (n + 1), binomCoeff k * (c ^ q) ^ k / (q * k + 1) +
          binomCoeff (n + 1) * (c ^ q) ^ (n + 1) / ((q * (n + 1 : ℕ) + 1) * (1 - c ^ q))) := by
  have hcq : c ^ q < 1 := pow_lt_one₀ hc0 hc1 hq
  have hint : IntervalIntegrable (arcFun q) volume 0 c := by
    refine (intervalIntegrable_arcFun hq).mono_set ?_
    rw [uIcc_of_le hc0, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hc1.le
  have hcont : Continuous fun s : ℝ ↦ binomPoly n (s ^ q) := by unfold binomPoly; fun_prop
  have hb {s : ℝ} (hs : s ∈ Icc 0 c) :
      binomPoly n (s ^ q) ≤ arcFun q s ∧
        arcFun q s ≤ binomPoly n (s ^ q) +
          binomCoeff (n + 1) / (1 - c ^ q) * s ^ (q * (n + 1)) := by
    have h1 : s ^ q ≤ c ^ q := pow_le_pow_left₀ hs.1 hs.2 q
    have h := binomPoly_bounds n (pow_nonneg hs.1 q) (h1.trans_lt hcq)
    rw [arcFun, one_div]
    refine ⟨h.1, h.2.trans (add_le_add le_rfl ?_)⟩
    rw [pow_mul, div_mul_eq_mul_div]
    have := binomCoeff_nonneg (n + 1)
    have := pow_nonneg hs.1 q
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.2 hcq) (by linarith)
  constructor
  · rw [← integral_binomPoly]
    exact integral_mono_on hc0 (hcont.intervalIntegrable _ _) hint fun s hs ↦ (hb hs).1
  · have hr : Continuous fun s : ℝ ↦ binomCoeff (n + 1) / (1 - c ^ q) * s ^ (q * (n + 1)) := by
      fun_prop
    refine (integral_mono_on hc0 hint ((hcont.add hr).intervalIntegrable _ _)
      fun s hs ↦ (hb hs).2).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (hcont.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
      integral_binomPoly, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero,
      show c ^ (q * (n + 1) + 1) = (c ^ q) ^ (n + 1) * c by rw [pow_succ, pow_mul],
      mul_add c]
    congr 1
    push_cast
    have : (1 - c ^ q) ≠ 0 := (sub_pos.2 hcq).ne'
    field_simp

/-- Rational bounds of `2 ∫₀^c (1 - s^q)^{-1/2} ds` from rational bounds of `c` and `c^q`. -/
private theorem two_mul_integral_mem {q n : ℕ} (hq : q ≠ 0) {c cl ch tl th : ℝ}
    (hcl : 0 ≤ cl) (hc1 : cl ≤ c) (hc2 : c ≤ ch) (hc : c < 1) (htl : 0 ≤ tl) (ht1 : tl ≤ c ^ q)
    (ht2 : c ^ q ≤ th) (hth : th < 1) :
    2 * ∫ s in (0 : ℝ)..c, arcFun q s ∈ Icc
      (2 * cl * ∑ k ∈ Finset.range (n + 1), binomCoeff k * tl ^ k / (q * k + 1))
      (2 * ch * (∑ k ∈ Finset.range (n + 1), binomCoeff k * th ^ k / (q * k + 1) +
        binomCoeff (n + 1) * th ^ (n + 1) / ((q * (n + 1 : ℕ) + 1) * (1 - th)))) := by
  have hc0 : 0 ≤ c := hcl.trans hc1
  have ht0 : 0 ≤ c ^ q := pow_nonneg hc0 q
  have hth0 : 0 ≤ th := ht0.trans ht2
  have h := integral_arcFun_bounds (n := n) hq hc0 hc
  have hsum {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      ∑ k ∈ Finset.range (n + 1), binomCoeff k * s ^ k / (q * k + 1) ≤
        ∑ k ∈ Finset.range (n + 1), binomCoeff k * t ^ k / (q * k + 1) :=
    Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst k) (binomCoeff_nonneg k))
      (by positivity)
  have hsum0 {s : ℝ} (hs : 0 ≤ s) :
      0 ≤ ∑ k ∈ Finset.range (n + 1), binomCoeff k * s ^ k / (q * k + 1) :=
    Finset.sum_nonneg fun k _ ↦ by
      have := binomCoeff_nonneg k
      positivity
  have ha := binomCoeff_nonneg (n + 1)
  constructor
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (mul_le_mul hc1 (hsum htl ht1) (hsum0 htl) hc0).trans h.1
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hr : binomCoeff (n + 1) * (c ^ q) ^ (n + 1) / ((q * (n + 1 : ℕ) + 1) * (1 - c ^ q)) ≤
        binomCoeff (n + 1) * th ^ (n + 1) / ((q * (n + 1 : ℕ) + 1) * (1 - th)) := by
      have : 0 < 1 - th := sub_pos.2 hth
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht2 _) ha) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine h.2.trans (mul_le_mul hc2 (add_le_add (hsum ht0 ht2) hr) ?_ (hc0.trans hc2))
    have : 0 < 1 - c ^ q := sub_pos.2 (ht2.trans_lt hth)
    exact add_nonneg (hsum0 ht0) (by positivity)

/-- `√3` to twenty decimals. -/
theorem sqrt_three_mem_d20 :
    √3 ∈ Icc (1.73205080756887729352 : ℝ) 1.73205080756887729353 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

/-- `arcConst 4 = 1.3110287771460599…`. -/
theorem arcConst_four_mem :
    arcConst 4 ∈ Icc (1.31102877714605 : ℝ) 1.31102877714606 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  set c : ℝ := √(√2 - 1)
  have hcsq : c ^ 2 = √2 - 1 := Real.sq_sqrt (sub_nonneg.2 h1)
  have : 0 ≤ c := Real.sqrt_nonneg _
  have s1 : (1.41421356237309504880 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have s2 : √2 ≤ (1.41421356237309504881 : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have c1 : (0.643594252905582624 : ℝ) ≤ c :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) (sub_le_sub_right s1 1))
  have c2 : c ≤ (0.643594252905582625 : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by norm_num, le_trans (sub_le_sub_right s2 1) (by norm_num)⟩
  have ht : c ^ 4 = 3 - 2 * √2 := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hcsq]
    linear_combination h2
  have hc1 : c < 1 := c2.trans_lt (by norm_num)
  have hpos : 0 < c := lt_of_lt_of_le (by norm_num) c1
  rw [arcConst_four_eq_two_mul hpos hcsq]
  have h := two_mul_integral_mem (q := 4) (n := 15) (by norm_num) (c := c)
    (cl := 0.643594252905582624) (ch := 0.643594252905582625)
    (tl := 0.17157287525380990238) (th := 0.17157287525380990240)
    (by norm_num) c1 c2 hc1 (by norm_num) (by rw [ht]; linarith) (by rw [ht]; linarith)
    (by norm_num)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  all_goals norm_num [Finset.sum_range_succ, binomCoeff, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial_succ]

/-- `arcConst 6 = 1.2143253239437908…`. -/
theorem arcConst_six_mem :
    arcConst 6 ∈ Icc (1.21432532394379 : ℝ) 1.21432532394380 := by
  have h2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  set c : ℝ := √((√3 - 1) / 2)
  have hcsq : c ^ 2 = (√3 - 1) / 2 := Real.sq_sqrt (by linarith)
  have : 0 ≤ c := Real.sqrt_nonneg _
  obtain ⟨s1, s2⟩ := sqrt_three_mem_d20
  have c1 : (0.605000333706055609 : ℝ) ≤ c :=
    Real.le_sqrt_of_sq_le (le_trans (b := (1.73205080756887729352 - 1) / 2) (by norm_num)
      (by linarith))
  have c2 : c ≤ (0.605000333706055610 : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by norm_num,
      le_trans (b := (1.73205080756887729353 - 1) / 2) (by linarith) (by norm_num)⟩
  have ht : c ^ 6 = (3 * √3 - 5) / 4 := by
    rw [show c ^ 6 = (c ^ 2) ^ 3 by ring, hcsq]
    linear_combination ((√3 - 3) / 8) * h2
  have hc1 : c < 1 := c2.trans_lt (by norm_num)
  have hpos : 0 < c := lt_of_lt_of_le (by norm_num) c1
  rw [arcConst_six_eq_two_mul hpos hcsq]
  have h := two_mul_integral_mem (q := 6) (n := 10) (by norm_num) (c := c)
    (cl := 0.605000333706055609) (ch := 0.605000333706055610)
    (tl := 0.04903810567665797013) (th := 0.04903810567665797016)
    (by norm_num) c1 c2 hc1 (by norm_num) (by rw [ht]; linarith) (by rw [ht]; linarith)
    (by norm_num)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  all_goals norm_num [Finset.sum_range_succ, binomCoeff, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial_succ]

end VoltageDrop
