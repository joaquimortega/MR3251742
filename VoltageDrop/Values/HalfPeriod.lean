/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Values.Product
public import VoltageDrop.Sigma.Periodic

/-!
# The value of `σ` at the centre of a cell in terms of an integral

The paper takes these values from Abramowitz and Stegun (18.14.7, 18.14.9, 18.13.15, 18.13.28). They
are proved here: the function `√(e / ℘)`, `e = ℘(d / 2)`, inverts the integral
`∫₀ˣ (1 - s^q)^{-1/2} ds` on `[0, d / 2]`. See `blueprint/E_values.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate
open scoped PeriodPair

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d : ℝ} {α : ℂ}

/-- The pair of periods `d`, `α d` for the two lattices of (4.3). -/
def IsParam.periodPair (h : IsParam q d α) : PeriodPair :=
  pair d α (ofReal_ne_zero.2 h.pos.ne') h.im_pos

/-- The lattice of the pair of periods. -/
theorem IsParam.coe_lattice_periodPair (h : IsParam q d α) :
    (h.periodPair.lattice : Set ℂ) = lattice d α :=
  coe_lattice_pair _ _

/-- Membership in the lattice of the pair of periods. -/
private theorem IsParam.mem_periodPair (h : IsParam q d α) {z : ℂ} :
    z ∈ h.periodPair.lattice ↔ z ∈ lattice d α := by
  rw [← SetLike.mem_coe, h.coe_lattice_periodPair]

/-- The `σ`-function of the pair of periods is the `σ`-function of the lattice. -/
private theorem IsParam.weierstrassSigma_periodPair (h : IsParam q d α) (z : ℂ) :
    h.periodPair.weierstrassSigma z = sigma (lattice d α) z := by
  rw [← sigma_coe_lattice, h.coe_lattice_periodPair]

/-- Multiplication by `α` as a permutation of the lattice. -/
private def IsParam.mulEquiv (h : IsParam q d α) :
    h.periodPair.lattice ≃ h.periodPair.lattice where
  toFun l := ⟨α * l, h.mem_periodPair.2 (h.mul_mem_iff.2 (h.mem_periodPair.1 l.property))⟩
  invFun l := ⟨α⁻¹ * l, h.mem_periodPair.2 (h.mul_mem_iff.1 (by
    rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero))]
    exact h.mem_periodPair.1 l.property))⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀
    (norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)) _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀
    (norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)) _)

/-- Conjugation as a permutation of the lattice. -/
private def IsParam.conjEquiv (h : IsParam q d α) :
    h.periodPair.lattice ≃ h.periodPair.lattice where
  toFun l := ⟨conj l, h.mem_periodPair.2 (h.conj_mem_iff.2 (h.mem_periodPair.1 l.property))⟩
  invFun l := ⟨conj l, h.mem_periodPair.2 (h.conj_mem_iff.2 (h.mem_periodPair.1 l.property))⟩
  left_inv l := Subtype.ext (conj_conj (l : ℂ))
  right_inv l := Subtype.ext (conj_conj (l : ℂ))

/-- `℘(α z) = α⁻² ℘(z)`. -/
theorem IsParam.weierstrassP_mul (h : IsParam q d α) (z : ℂ) :
    ℘[h.periodPair] (α * z) = (α ^ 2)⁻¹ * ℘[h.periodPair] z := by
  have : α ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)
  unfold PeriodPair.weierstrassP
  rw [← h.mulEquiv.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  change 1 / (α * z - α * l) ^ 2 - 1 / (α * l) ^ 2 = _
  rw [← mul_sub, mul_pow, mul_pow]
  simp only [one_div, mul_inv]
  ring

/-- `℘` commutes with the conjugation. -/
theorem IsParam.weierstrassP_conj (h : IsParam q d α) (z : ℂ) :
    ℘[h.periodPair] (conj z) = conj (℘[h.periodPair] z) := by
  unfold PeriodPair.weierstrassP
  rw [conj_tsum, ← h.conjEquiv.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  change 1 / (conj z - conj (l : ℂ)) ^ 2 - 1 / conj (l : ℂ) ^ 2 = _
  simp only [map_sub, map_div₀, map_one, map_pow]

/-- `℘` vanishes at the centre of the cell. -/
theorem IsParam.weierstrassP_center (h : IsParam q d α) :
    ℘[h.periodPair] (center q d) = 0 := by
  set L := h.periodPair with hL
  have hper (z : ℂ) : ℘[L] (z - d) = ℘[L] z :=
    L.weierstrassP_sub_coe z ⟨d, L.ω₁_mem_lattice⟩
  cases h with
  | square =>
    have hb : I * center 4 1 = center 4 1 - ((1 : ℝ) : ℂ) := by
      rw [center_four, ofReal_one]
      linear_combination (1 / 2 : ℂ) * I_sq
    have h1 := IsParam.square.weierstrassP_mul (center 4 1)
    rw [← hL, hb, hper, I_sq] at h1
    norm_num at h1
    linear_combination h1 / 2
  | triangular =>
    set b := center 6 triSide
    set a : ℂ := exp (π / 3 * I) with ha
    have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hs0 : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have haval : a = (1 + (√3 : ℝ) * I) / 2 := by
      rw [ha, show (π / 3 * I : ℂ) = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
        ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast
      ring
    have hbval : b = triSide / 2 * (1 + I / (√3 : ℝ)) := by
      simp only [b, center, Nat.cast_ofNat, Real.tan_pi_div_six]
      push_cast
      ring
    have hb : a * (a * b) = b - triSide := by
      rw [haval, hbval]
      field_simp
      ring_nf
      rw [I_pow_three, I_sq]
      linear_combination ((triSide : ℂ) * (I - (√3 : ℝ))) * hs
    have h1 : ℘[L] (a * (a * b)) = (a ^ 2)⁻¹ * ℘[L] (a * b) :=
      IsParam.triangular.weierstrassP_mul (a * b)
    have h2 : ℘[L] (a * b) = (a ^ 2)⁻¹ * ℘[L] b := IsParam.triangular.weierstrassP_mul b
    rw [hb, hper, h2, ← mul_assoc, ← mul_inv, ← pow_add] at h1
    have h4 : a ^ (2 + 2) ≠ 1 := by
      have hp := IsParam.triangular.isPrimitiveRoot
      rw [← ha] at hp
      exact hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have : ((a ^ (2 + 2))⁻¹ - 1) * ℘[L] b = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (by simpa using h4))

/-- A point whose imaginary part is non-zero and smaller than the height of the lattice is not a
lattice point. -/
private theorem IsParam.notMem_of_im (h : IsParam q d α) {w : ℂ} (h0 : w.im ≠ 0)
    (h1 : |w.im| < d * α.im) : w ∉ lattice d α := by
  rintro ⟨m, n, rfl⟩
  have him : ((m : ℂ) * d + n * (α * d)).im = n * (d * α.im) := by
    simp [mul_comm]
  have hpos : 0 < d * α.im := mul_pos h.pos h.im_pos
  rw [him] at h0 h1
  rw [abs_mul, abs_of_pos hpos] at h1
  have : |(n : ℝ)| < 1 := by
    by_contra hc
    exact absurd h1 (not_lt.2 (le_mul_of_one_le_left hpos.le (not_lt.1 hc)))
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simp [this] at h0

/-- The angle `π / q` is acute, and its tangent is small compared with the height of the cell. -/
private theorem IsParam.tan_bounds (h : IsParam q d α) :
    0 < Real.cos (π / q) ∧ 0 < Real.tan (π / q) ∧ Real.tan (π / q) < 2 * α.im := by
  cases h with
  | square =>
    simp only [Nat.cast_ofNat, Real.cos_pi_div_four, Real.tan_pi_div_four, I_im]
    exact ⟨by positivity, by norm_num, by norm_num⟩
  | triangular =>
    have him : (exp (π / 3 * I)).im = √3 / 2 := by
      rw [show (π / 3 * I : ℂ) = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I_im, Real.sin_pi_div_three]
    simp only [Nat.cast_ofNat, Real.cos_pi_div_six, Real.tan_pi_div_six, him]
    refine ⟨by positivity, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The imaginary part of the centre. -/
private theorem center_im (q : ℕ) (d : ℝ) : (center q d).im = d / 2 * Real.tan (π / q) := by
  simp [center, -ofReal_tan]

/-- The translates of the centre by real numbers are not lattice points. -/
private theorem IsParam.ofReal_add_center_notMem (h : IsParam q d α) (x : ℝ) :
    (x : ℂ) + center q d ∉ lattice d α ∧ (x : ℂ) - center q d ∉ lattice d α := by
  obtain ⟨-, ht, ht'⟩ := h.tan_bounds
  have hpos : 0 < d / 2 * Real.tan (π / q) := mul_pos (half_pos h.pos) ht
  have hlt : d / 2 * Real.tan (π / q) < d * α.im := by
    nlinarith [mul_lt_mul_of_pos_left ht' h.pos]
  constructor
  · apply h.notMem_of_im <;> simp only [add_im, ofReal_im, zero_add, center_im]
    · exact hpos.ne'
    · rwa [abs_of_pos hpos]
  · apply h.notMem_of_im <;> simp only [sub_im, ofReal_im, zero_sub, center_im, abs_neg]
    · exact neg_ne_zero.2 hpos.ne'
    · rwa [abs_of_pos hpos]

/-- The real points between `0` and `d` are not lattice points. -/
private theorem IsParam.ofReal_notMem (h : IsParam q d α) {x : ℝ} (h0 : 0 < x) (h1 : x < d) :
    (x : ℂ) ∉ lattice d α := by
  intro hx
  have := h.le_norm hx (ofReal_ne_zero.2 h0.ne')
  rw [norm_real, Real.norm_of_nonneg h0.le] at this
  linarith

/-- `℘` is real on the real axis. -/
private theorem IsParam.weierstrassP_ofReal (h : IsParam q d α) (x : ℝ) :
    ((℘[h.periodPair] x).re : ℂ) = ℘[h.periodPair] x := by
  refine conj_eq_iff_re.1 ?_
  rw [← h.weierstrassP_conj, conj_ofReal]

/-- The Eisenstein sums of order not divisible by `q` vanish. -/
private theorem IsParam.G_eq_zero (h : IsParam q d α) {n : ℕ} (hn : ¬q ∣ n) :
    h.periodPair.G n = 0 := by
  have h1 : h.periodPair.G n = (α ^ n)⁻¹ * h.periodPair.G n := by
    unfold PeriodPair.G
    conv_lhs => rw [← h.mulEquiv.tsum_eq]
    rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    change ((α * l) ^ n)⁻¹ = _
    rw [mul_pow, mul_inv]
  have h2 : α ^ n ≠ 1 := fun hc ↦ hn (h.isPrimitiveRoot.dvd_of_pow_eq_one n hc)
  have : ((α ^ n)⁻¹ - 1) * h.periodPair.G n = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (by simpa using h2))

/-- `℘(x) → +∞` as `x → 0⁺`. -/
private theorem tendsto_re_weierstrassP (L : PeriodPair) :
    Tendsto (fun x : ℝ ↦ (℘[L] x).re) (𝓝[>] 0) atTop := by
  have hP (x : ℝ) : (℘[L] x).re = (L.weierstrassPExcept 0 x).re + (x ^ 2)⁻¹ := by
    have := L.weierstrassPExcept_add (0 : L.lattice) x
    simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero] at this
    rw [← this, add_re, one_div, ← ofReal_pow, ← ofReal_inv, ofReal_re]
  simp only [hP]
  have hc : Tendsto (fun x : ℝ ↦ (L.weierstrassPExcept 0 x).re) (𝓝[>] 0)
      (𝓝 (L.weierstrassPExcept 0 (0 : ℝ)).re) := by
    have h1 : ContinuousAt (L.weierstrassPExcept 0) ((0 : ℝ) : ℂ) := by
      rw [ofReal_zero]
      exact (L.analyticAt_weierstrassPExcept 0).continuousAt
    exact (continuous_re.continuousAt.comp
      (h1.comp continuous_ofReal.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
  refine hc.add_atTop ?_
  have h2 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using pow_pos hx 2
  exact tendsto_inv_nhdsGT_zero.comp h2

/-- The number `e = ℘(d / 2)` is a non-zero real number with `4 e³ = g₂ e + g₃`. -/
private theorem IsParam.weierstrassP_half_ne_zero (h : IsParam q d α) :
    ℘[h.periodPair] (d / 2) ≠ 0 ∧ 4 * ℘[h.periodPair] (d / 2) ^ 3 -
      h.periodPair.g₂ * ℘[h.periodPair] (d / 2) - h.periodPair.g₃ = 0 := by
  set L := h.periodPair with hL
  have hmem : (d / 2 : ℂ) ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hodd : ℘'[L] (d / 2) = 0 := by
    have h1 := L.derivWeierstrassP_add_coe (-(d / 2)) ⟨d, L.ω₁_mem_lattice⟩
    rw [show -((d : ℂ) / 2) + d = d / 2 by ring, L.derivWeierstrassP_neg] at h1
    linear_combination h1 / 2
  refine ⟨fun he ↦ ?_, ?_⟩
  · have hb : center q d ∉ L.lattice := fun hc ↦ h.center_notMem (h.mem_periodPair.1 hc)
    have hp := sigma_add_mul_sigma_sub L hmem hb
    rw [hL, h.weierstrassP_center, ← hL, he, sub_zero, zero_mul, zero_mul, mul_eq_zero,
      L.weierstrassSigma_eq_zero_iff, L.weierstrassSigma_eq_zero_iff, h.mem_periodPair,
      h.mem_periodPair] at hp
    have h2 := h.ofReal_add_center_notMem (d / 2)
    push_cast at h2
    exact hp.elim h2.1 h2.2
  · rw [← L.derivWeierstrassP_sq _ hmem, hodd]
    ring

/-- The number `e = ℘(d / 2)` is positive. -/
private theorem IsParam.re_weierstrassP_half_pos (h : IsParam q d α) :
    0 < (℘[h.periodPair] (d / 2 : ℝ)).re := by
  set L := h.periodPair with hL
  set f : ℝ → ℝ := fun x ↦ (℘[L] x).re
  have hreal (x : ℝ) : (f x : ℂ) = ℘[L] x := h.weierstrassP_ofReal x
  have hd := h.pos
  change 0 < f (d / 2)
  have hne : f (d / 2) ≠ 0 := by
    intro h0
    refine h.weierstrassP_half_ne_zero.1 ?_
    rw [← hL, show (d / 2 : ℂ) = ((d / 2 : ℝ) : ℂ) by push_cast; rfl, ← hreal, h0, ofReal_zero]
  refine (lt_or_gt_of_ne hne).resolve_left fun hneg ↦ ?_
  obtain ⟨x₁, hx₁, hx₁'⟩ : ∃ x, 0 < f x ∧ x ∈ Ioo 0 (d / 2) :=
    (((tendsto_re_weierstrassP L).eventually_gt_atTop 0).and
      (Ioo_mem_nhdsGT (half_pos hd))).exists
  have hcont : ContinuousOn f (Icc x₁ (d / 2)) := by
    intro x hx
    have hx0 : 0 < x := hx₁'.1.trans_le hx.1
    have hxm : (x : ℂ) ∉ L.lattice := fun hc ↦
      h.ofReal_notMem hx0 (by linarith [hx.2]) (h.mem_periodPair.1 hc)
    exact (continuous_re.continuousAt.comp ((L.analyticOnNhd_weierstrassP _ hxm).continuousAt.comp
      continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨x₀, hx₀, h0⟩ := intermediate_value_Icc' hx₁'.2.le hcont ⟨hneg.le, hx₁.le⟩
  have hxm : (x₀ : ℂ) ∉ L.lattice := fun hc ↦
    h.ofReal_notMem (hx₁'.1.trans_le hx₀.1) (by linarith [hx₀.2]) (h.mem_periodPair.1 hc)
  have hb : center q d ∉ L.lattice := fun hc ↦ h.center_notMem (h.mem_periodPair.1 hc)
  have hp := sigma_add_mul_sigma_sub L hxm hb
  rw [hL, h.weierstrassP_center, ← hL, ← hreal, h0, ofReal_zero, sub_zero, zero_mul, zero_mul,
    mul_eq_zero, L.weierstrassSigma_eq_zero_iff, L.weierstrassSigma_eq_zero_iff,
    h.mem_periodPair, h.mem_periodPair] at hp
  exact hp.elim (h.ofReal_add_center_notMem x₀).1 (h.ofReal_add_center_notMem x₀).2

/-- The number `e = ℘(d / 2)` is positive, and the differential equation of `℘` is
`℘'² = 4 (℘³ - e² ℘)` for the square lattice and `℘'² = 4 (℘³ - e³)` for the triangular lattice. -/
theorem IsParam.exists_weierstrassP_half (h : IsParam q d α) :
    ∃ e : ℝ, 0 < e ∧ ℘[h.periodPair] (d / 2) = e ∧ ∀ z ∉ lattice d α,
      ℘'[h.periodPair] z ^ 2 =
        4 * (℘[h.periodPair] z ^ 3 - e ^ (q / 2) * ℘[h.periodPair] z ^ (3 - q / 2)) := by
  set L := h.periodPair with hL
  set e := (℘[L] (d / 2 : ℝ)).re
  have he : ℘[L] (d / 2) = e := by
    rw [show (d / 2 : ℂ) = ((d / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact (h.weierstrassP_ofReal _).symm
  have he0 : (e : ℂ) ≠ 0 := ofReal_ne_zero.2 h.re_weierstrassP_half_pos.ne'
  have hcub := h.weierstrassP_half_ne_zero.2
  rw [← hL, he] at hcub
  refine ⟨e, h.re_weierstrassP_half_pos, he, fun z hz ↦ ?_⟩
  rw [L.derivWeierstrassP_sq z fun hc ↦ hz (h.mem_periodPair.1 hc)]
  cases h with
  | square =>
    have h3 : L.g₃ = 0 := by
      rw [PeriodPair.g₃, hL, IsParam.square.G_eq_zero (by decide), mul_zero]
    have h2 : L.g₂ = 4 * (e : ℂ) ^ 2 := by
      rw [h3, sub_zero] at hcub
      refine mul_right_cancel₀ he0 ?_
      linear_combination -hcub
    rw [h2, h3]
    norm_num
    ring
  | triangular =>
    have h2 : L.g₂ = 0 := by
      rw [PeriodPair.g₂, hL, IsParam.triangular.G_eq_zero (by decide), mul_zero]
    have h3 : L.g₃ = 4 * (e : ℂ) ^ 3 := by
      rw [h2, zero_mul, sub_zero] at hcub
      linear_combination -hcub
    rw [h2, h3]
    norm_num
    ring

/-- `(1 - s^q)^{-1/2}` is integrable on `[0, 1]`. -/
private theorem intervalIntegrable_arc {q : ℕ} (hq : q ≠ 0) :
    IntervalIntegrable (fun s : ℝ ↦ 1 / √(1 - s ^ q)) MeasureTheory.volume 0 1 := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2) : ℝ))
      MeasureTheory.volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show (-1 : ℝ) < -(1 / 2) by norm_num)).comp_sub_left 1
    simpa using h.symm
  refine h1.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [uIoc_of_le zero_le_one]
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 ?_
  have h2 : ∀ᵐ s : ℝ, s ≠ 1 := by
    simp [MeasureTheory.ae_iff]
  filter_upwards [h2] with s hs1 hs
  have hs' : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne hs.2 hs1)
  have hle : 1 - s ≤ 1 - s ^ q := by
    have := pow_le_of_le_one hs.1.le hs.2 hq
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hs'.le, ← Real.sqrt_eq_rpow, one_div]
  gcongr

/-- The function `℘` on `(0, d / 2]` decreases from `+∞` to `e`. -/
private theorem IsParam.weierstrassP_real (h : IsParam q d α) :
    (∀ x ∈ Ioo 0 d, HasDerivAt (fun t : ℝ ↦ (℘[h.periodPair] t).re)
      (℘'[h.periodPair] x).re x ∧ ((℘'[h.periodPair] x).re : ℂ) = ℘'[h.periodPair] x) ∧
    (∀ x ∈ Ioo 0 (d / 2), (℘'[h.periodPair] x).re < 0) ∧
    ∀ x ∈ Ioo 0 (d / 2), (℘[h.periodPair] (d / 2 : ℝ)).re < (℘[h.periodPair] x).re := by
  set L := h.periodPair
  have hd := h.pos
  set f : ℝ → ℝ := fun x ↦ (℘[L] x).re
  set f' : ℝ → ℝ := fun x ↦ (℘'[L] x).re
  have hnm {x : ℝ} (h0 : 0 < x) (h1 : x < d) : (x : ℂ) ∉ L.lattice := fun hc ↦
    h.ofReal_notMem h0 h1 (h.mem_periodPair.1 hc)
  have hder : ∀ x ∈ Ioo 0 d, HasDerivAt f (f' x) x ∧ (f' x : ℂ) = ℘'[L] x := by
    intro x hx
    have h1 : HasDerivAt ℘[L] (℘'[L] x) x := by
      have := (L.analyticOnNhd_weierstrassP _ (hnm hx.1 hx.2)).differentiableAt.hasDerivAt
      rwa [L.deriv_weierstrassP] at this
    have h2 : HasDerivAt f (f' x) x := reCLM.hasFDerivAt.comp_hasDerivAt x h1.comp_ofReal
    have h3 : HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' x : ℂ) x := h2.ofReal_comp
    rw [show (fun t : ℝ ↦ (f t : ℂ)) = fun t : ℝ ↦ ℘[L] t from
      funext h.weierstrassP_ofReal] at h3
    exact ⟨h2, h3.unique h1.comp_ofReal⟩
  have hsub : Ioo 0 (d / 2) ⊆ Ioo 0 d := Ioo_subset_Ioo_right (by linarith)
  have hne : ∀ x ∈ Ioo 0 (d / 2), f' x ≠ 0 := by
    intro x hx h0
    have h2x : ((2 * x : ℝ) : ℂ) ∉ L.lattice :=
      hnm (by linarith [hx.1]) (by linarith [hx.2])
    refine L.weierstrassSigma_ne_zero h2x ?_
    rw [ofReal_mul, ofReal_ofNat, sigma_two_mul L (hnm hx.1 (hsub hx).2),
      ← (hder x (hsub hx)).2, h0, ofReal_zero, neg_zero, zero_mul]
  have hcont : ContinuousOn f' (Ioo 0 (d / 2)) := by
    intro x hx
    exact (continuous_re.continuousAt.comp
      ((L.analyticOnNhd_derivWeierstrassP _ (hnm hx.1 (hsub hx).2)).continuousAt.comp
        continuous_ofReal.continuousAt)).continuousWithinAt
  have hneg : ∀ x ∈ Ioo 0 (d / 2), f' x < 0 := by
    intro x hx
    refine (lt_or_gt_of_ne (hne x hx)).resolve_right fun hpos ↦ ?_
    have hall : ∀ y ∈ Ioo 0 (d / 2), 0 < f' y := by
      intro y hy
      refine (lt_or_gt_of_ne (hne y hy)).resolve_left fun hlt ↦ ?_
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value hy hx hcont
        ⟨hlt.le, hpos.le⟩
      exact hne z hz hz0
    have hmono : MonotoneOn f (Ioc 0 x) := by
      have hIoc : Ioc 0 x ⊆ Ioo 0 (d / 2) := fun y hy ↦ ⟨hy.1, hy.2.trans_lt hx.2⟩
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ioc _ _)
        (fun y hy ↦ (hder y (hsub (hIoc hy))).1.continuousAt.continuousWithinAt)
        (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · exact (hder y (hsub (hIoc (interior_subset hy)))).1.hasDerivWithinAt
      · exact (hall y (hIoc (interior_subset hy))).le
    obtain ⟨y, hy, hy'⟩ : ∃ y, f x < f y ∧ y ∈ Ioo 0 x :=
      (((tendsto_re_weierstrassP L).eventually_gt_atTop (f x)).and
        (Ioo_mem_nhdsGT hx.1)).exists
    exact hy.not_ge (hmono ⟨hy'.1, hy'.2.le⟩ ⟨hx.1, le_rfl⟩ hy'.2.le)
  refine ⟨hder, hneg, fun x hx ↦ ?_⟩
  have hIcc : Icc x (d / 2) ⊆ Ioo 0 d := fun y hy ↦
    ⟨hx.1.trans_le hy.1, hy.2.trans_lt (by linarith)⟩
  have hanti : StrictAntiOn f (Icc x (d / 2)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc _ _)
      (fun y hy ↦ (hder y (hIcc hy)).1.continuousAt.continuousWithinAt)
      (fun y hy ↦ (hder y (hIcc (interior_subset hy))).1.hasDerivWithinAt) (fun y hy ↦ ?_)
    rw [interior_Icc] at hy
    exact hneg y ⟨hx.1.trans hy.1, hy.2⟩
  exact hanti ⟨le_rfl, hx.2.le⟩ ⟨hx.2.le, le_rfl⟩ hx.2

/-- The function `s = √(e / ℘)` solves `s' = √e √(1 - s^q)` on `(0, d / 2)`. -/
private theorem IsParam.hasDerivAt_sqrt_div (h : IsParam q d α) {e : ℝ}
    (he : ℘[h.periodPair] (d / 2) = e) {x : ℝ} (hx : x ∈ Ioo 0 (d / 2)) :
    √(e / (℘[h.periodPair] x).re) ∈ Ioo 0 1 ∧
      HasDerivAt (fun t : ℝ ↦ √(e / (℘[h.periodPair] t).re))
        (√e * √(1 - √(e / (℘[h.periodPair] x).re) ^ q)) x := by
  obtain ⟨e', he', heq, hode⟩ := h.exists_weierstrassP_half
  obtain rfl : e' = e := ofReal_injective (heq.symm.trans he)
  obtain ⟨hder, hneg, hgt⟩ := h.weierstrassP_real
  have hxd : x ∈ Ioo 0 d := ⟨hx.1, hx.2.trans (by linarith [h.pos])⟩
  have hfe : e' < (℘[h.periodPair] x).re := by
    have h1 : (℘[h.periodPair] (d / 2 : ℝ)).re = e' := by
      rw [show ((d / 2 : ℝ) : ℂ) = d / 2 by push_cast; rfl, he, ofReal_re]
    exact h1 ▸ hgt x hx
  have hf' := hneg x hx
  obtain ⟨hD, hreal'⟩ := hder x hxd
  have hode' := hode x fun hc ↦ h.ofReal_notMem hxd.1 hxd.2 hc
  rw [← hreal', ← h.weierstrassP_ofReal] at hode'
  set f := (℘[h.periodPair] x).re with hfdef
  set f' := (℘'[h.periodPair] x).re
  replace hode' : f' ^ 2 = 4 * (f ^ 3 - e' ^ (q / 2) * f ^ (3 - q / 2)) := by
    exact_mod_cast hode'
  have hf0 : 0 < f := he'.trans hfe
  have hr : 0 < e' / f := div_pos he' hf0
  have hr1 : e' / f < 1 := (div_lt_one hf0).2 hfe
  have hs1 : √(e' / f) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hr1
  refine ⟨⟨Real.sqrt_pos.2 hr, hs1⟩, ?_⟩
  obtain ⟨k, hk, hk3⟩ : ∃ k, q = 2 * k ∧ (k = 2 ∨ k = 3) := by
    cases h
    · exact ⟨2, rfl, Or.inl rfl⟩
    · exact ⟨3, rfl, Or.inr rfl⟩
  have hq2 : q / 2 = k := by omega
  have hsq : √(e' / f) ^ q = (e' / f) ^ k := by
    rw [hk, pow_mul, Real.sq_sqrt hr.le]
  rw [hq2] at hode'
  have hD' : HasDerivAt (fun t : ℝ ↦ √(e' / (℘[h.periodPair] t).re))
      ((0 * f - e' * f') / f ^ 2 / (2 * √(e' / f))) x :=
    (HasDerivAt.div (hasDerivAt_const x e') hD hf0.ne').sqrt hr.ne'
  have hpos : 0 < (0 * f - e' * f') / f ^ 2 / (2 * √(e' / f)) := by
    refine div_pos (div_pos ?_ (pow_pos hf0 2)) (mul_pos two_pos (Real.sqrt_pos.2 hr))
    nlinarith [mul_neg_of_pos_of_neg he' hf']
  convert hD' using 1
  rw [hsq, ← Real.sqrt_mul he'.le]
  refine (Real.sqrt_eq_iff_eq_sq ?_ hpos.le).2 ?_
  · exact mul_nonneg he'.le (sub_nonneg.2 (pow_le_one₀ hr.le hr1.le))
  have hsq' : ((0 * f - e' * f') / f ^ 2 / (2 * √(e' / f))) ^ 2 = e' * f' ^ 2 / (4 * f ^ 3) := by
    have hf1 := hf0.ne'
    have he1 := he'.ne'
    rw [div_pow, mul_pow, Real.sq_sqrt hr.le]
    field_simp
    ring
  rw [hsq', hode']
  have hf1 := hf0.ne'
  rcases hk3 with rfl | rfl <;> simp only [div_pow, Nat.reduceSub, pow_one, pow_zero] <;>
    field_simp

/-- The integral `∫₀¹ (1 - s^q)^{-1/2} ds`. -/
def arcConst (q : ℕ) : ℝ := ∫ s in (0 : ℝ)..1, 1 / √(1 - s ^ q)

/-- The half period in terms of `e = ℘(d / 2)`. -/
theorem IsParam.arcConst_eq (h : IsParam q d α) {e : ℝ} (he : ℘[h.periodPair] (d / 2) = e) :
    arcConst q = √e * (d / 2) := by
  have hd := h.pos
  have hq : q ≠ 0 := by have := h.four_le; omega
  obtain ⟨e', he', heq, -⟩ := h.exists_weierstrassP_half
  obtain rfl : e' = e := ofReal_injective (heq.symm.trans he)
  set L := h.periodPair with hL
  set g : ℝ → ℝ := fun s ↦ 1 / √(1 - s ^ q) with hg
  set Φ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, g s
  set S : ℝ → ℝ := fun x ↦ √(e' / (℘[L] x).re) with hS
  have hint := intervalIntegrable_arc hq
  have hΦc : ContinuousOn Φ (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' hint (a := 0) left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at this
  have hS0 : S 0 = 0 := by simp [hS]
  have hS1 : S (d / 2) = 1 := by
    have : (℘[L] (d / 2 : ℝ)).re = e' := by
      rw [show ((d / 2 : ℝ) : ℂ) = d / 2 by push_cast; rfl, he, ofReal_re]
    simp only [hS, this, div_self he'.ne', Real.sqrt_one]
  have hSmem : ∀ x ∈ Icc 0 (d / 2), S x ∈ Icc 0 1 := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h0
    · rw [hS0]; exact ⟨le_rfl, zero_le_one⟩
    rcases hx.2.eq_or_lt with rfl | h1
    · rw [hS1]; exact ⟨zero_le_one, le_rfl⟩
    exact Ioo_subset_Icc_self (h.hasDerivAt_sqrt_div he ⟨h0, h1⟩).1
  have hSc : ContinuousOn S (Icc 0 (d / 2)) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h0
    · have h1 : Tendsto S (𝓝[>] 0) (𝓝 0) := by
        have := ((tendsto_re_weierstrassP L).inv_tendsto_atTop.const_mul e').sqrt
        simpa only [mul_zero, Real.sqrt_zero, Pi.inv_apply, ← div_eq_mul_inv] using this
      have h2 : ContinuousWithinAt S (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hS0]
        exact h1
      exact h2.mono Icc_subset_Ici_self
    have hxm : (x : ℂ) ∉ L.lattice := fun hc ↦
      h.ofReal_notMem h0 (by linarith [hx.2]) (h.mem_periodPair.1 hc)
    have hf : ContinuousAt (fun t : ℝ ↦ (℘[L] t).re) x :=
      continuous_re.continuousAt.comp ((L.analyticOnNhd_weierstrassP _ hxm).continuousAt.comp
        continuous_ofReal.continuousAt)
    have hfx : (℘[L] x).re ≠ 0 := by
      intro h0'
      have := hSmem x hx
      rcases hx.2.eq_or_lt with rfl | h1
      · change √(e' / (℘[L] ((d / 2 : ℝ) : ℂ)).re) = 1 at hS1
        rw [h0', div_zero, Real.sqrt_zero] at hS1
        exact zero_ne_one hS1
      · have := (h.hasDerivAt_sqrt_div he ⟨h0, h1⟩).1.1
        rw [← hL, h0', div_zero, Real.sqrt_zero] at this
        exact lt_irrefl _ this
    exact ((continuousAt_const.div hf hfx).sqrt).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo 0 (d / 2), HasDerivAt (Φ ∘ S) (√e') x := by
    intro x hx
    obtain ⟨hmem, hD⟩ := h.hasDerivAt_sqrt_div he hx
    rw [← hL] at hmem hD
    change S x ∈ Ioo 0 1 at hmem
    change HasDerivAt S (√e' * √(1 - S x ^ q)) x at hD
    have hpos : 0 < 1 - S x ^ q := sub_pos.2 (pow_lt_one₀ hmem.1.le hmem.2 hq)
    have hgc : ContinuousAt g (S x) :=
      continuousAt_const.div (by fun_prop) (Real.sqrt_pos.2 hpos).ne'
    have hΦd : HasDerivAt Φ (g (S x)) (S x) := by
      refine intervalIntegral.integral_hasDerivAt_right (hint.mono_set ?_)
        (Measurable.stronglyMeasurable (by fun_prop)).stronglyMeasurableAtFilter hgc
      rw [uIcc_of_le hmem.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hmem.2.le
    have := hΦd.comp x hD
    have h1 : g (S x) * (√e' * √(1 - S x ^ q)) = √e' := by
      have := (Real.sqrt_pos.2 hpos).ne'
      simp only [hg]
      field_simp
    rwa [h1] at this
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (half_pos hd).le
    (hΦc.comp hSc hSmem) hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Function.comp_apply,
    Function.comp_apply, hS1, hS0] at hFTC
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  rw [hΦ0, sub_zero] at hFTC
  change Φ 1 = _
  rw [← hFTC, mul_comm]

/-- The argument of `σ` at the centre `b` of the cell is that of `b`. -/
theorem IsParam.sigma_center (h : IsParam q d α) :
    sigma (lattice d α) (center q d) =
      ‖sigma (lattice d α) (center q d)‖ * exp (π / q * I) := by
  have hd := h.pos
  have : α ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)
  obtain ⟨g, hg, hg0, hmul⟩ := exists_sigma_eq_mul (ofReal_ne_zero.2 hd.ne') h.im_pos
  obtain ⟨hcos, htan, htan'⟩ := h.tan_bounds
  set b := center q d with hb
  have hbim : b.im = d / 2 * Real.tan (π / q) := center_im q d
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, zero_im] at hbim
    exact (mul_pos (half_pos hd) htan).ne hbim
  have hnm (t : ℝ) (ht : t ∈ Ioc 0 1) : (t : ℂ) * b ∉ lattice d α := by
    have him : ((t : ℂ) * b).im = t * (d / 2 * Real.tan (π / q)) := by
      rw [im_ofReal_mul, hbim]
    have hpos : 0 < t * (d / 2 * Real.tan (π / q)) :=
      mul_pos ht.1 (mul_pos (half_pos hd) htan)
    refine h.notMem_of_im (him ▸ hpos.ne') ?_
    rw [him, abs_of_pos hpos]
    refine (mul_le_of_le_one_left (mul_pos (half_pos hd) htan).le ht.2).trans_lt ?_
    nlinarith [mul_lt_mul_of_pos_left htan' hd]
  have hreal (t : ℝ) (ht : t ∈ Ioc 0 1) : ((g (t * b)).re : ℂ) = g (t * b) := by
    refine conj_eq_iff_re.1 ?_
    set w : ℂ := t * b with hw
    have hw0 : w ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ht.1.ne') hb0
    have hαw : α * conj w = w := by
      rw [hw, map_mul, conj_ofReal, mul_left_comm, h.mul_conj_center]
    have hσ : sigma (lattice d α) w = α * conj (sigma (lattice d α) w) := by
      conv_lhs => rw [← hαw]
      rw [h.sigma_mul, h.sigma_conj]
    rw [hmul, map_mul, ← mul_assoc, hαw] at hσ
    exact (mul_left_cancel₀ hw0 hσ).symm
  set r : ℝ → ℝ := fun t ↦ (g (t * b)).re with hr
  have hrc : Continuous r :=
    continuous_re.comp (hg.continuous.comp (continuous_ofReal.mul continuous_const))
  have hr1 : 0 < r 1 := by
    by_contra hc
    have hr0 : r 0 = 1 := by simp [hr, hg0]
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hrc.continuousOn
      ⟨not_lt.1 hc, hr0 ▸ zero_le_one⟩
    have ht' : t ∈ Ioc 0 1 := by
      refine ⟨ht.1.lt_of_ne fun h0 ↦ ?_, ht.2⟩
      rw [← h0, hr0] at ht0
      exact one_ne_zero ht0
    have h1 : sigma (lattice d α) (t * b) = 0 := by
      rw [hmul, ← hreal t ht', show (g (t * b)).re = 0 from ht0, ofReal_zero, mul_zero]
    exact hnm t ht' ((sigma_eq_zero_iff (ofReal_ne_zero.2 hd.ne') h.im_pos).1 h1)
  set c : ℝ := d / 2 / Real.cos (π / q) with hc
  have hc0 : 0 < c := div_pos (half_pos hd) hcos
  have hpolar : b = c * exp (π / q * I) := by
    have hC : ((Real.cos (π / q) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hcos.ne'
    rw [show (π / q * I : ℂ) = ((π / q : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, hb, center, hc, Real.tan_eq_sin_div_cos]
    push_cast [-ofReal_cos, -ofReal_sin]
    field_simp
  have hσb : sigma (lattice d α) b = (c * r 1 : ℝ) * exp (π / q * I) := by
    have h1 := hreal 1 ⟨one_pos, le_rfl⟩
    have h2 : g b = (r 1 : ℂ) := by
      simp only [hr]
      rw [h1, ofReal_one, one_mul]
    rw [hmul, h2, ofReal_mul]
    nth_rewrite 1 [hpolar]
    ring
  have hnorm : ‖sigma (lattice d α) b‖ = c * r 1 := by
    rw [hσb, norm_mul, norm_real, Real.norm_of_nonneg (mul_pos hc0 hr1).le,
      show (π / q * I : ℂ) = ((π / q : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
      mul_one]
  rw [hnorm, hσb]

/-- The modulus of `σ` at the centre of a square. -/
theorem norm_sigma_center_square :
    ‖sigma squareLattice (center 4 1)‖ = Real.exp (π / 4) / (2 * arcConst 4) := by
  have h := IsParam.square
  set L := h.periodPair with hL
  obtain ⟨e, he, heq, -⟩ := h.exists_weierstrassP_half
  have harc := h.arcConst_eq heq
  change ‖sigma (lattice (1 : ℝ) I) (center 4 1)‖ = _
  set σ := sigma (lattice ((1 : ℝ) : ℂ) I) with hσ
  set b := center 4 1
  have hLσ : L.weierstrassSigma = σ := funext h.weierstrassSigma_periodPair
  set u : ℂ := ((1 : ℝ) : ℂ) / 2 with hu
  have hum : u ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hbm : b ∉ L.lattice := fun hc ↦ h.center_notMem (h.mem_periodPair.1 hc)
  have hp := sigma_add_mul_sigma_sub L hum hbm
  have hbv : b = (1 + I) / 2 := center_four
  have hu2 : u = 1 / 2 := by rw [hu, ofReal_one]
  rw [hL, h.weierstrassP_center, ← hL, heq, hLσ, zero_sub] at hp
  have hIu : ‖σ (I * u)‖ = ‖σ u‖ := by
    rw [hσ, h.sigma_mul, norm_mul, norm_I, one_mul]
  have h1 : ‖σ (u - b)‖ = ‖σ u‖ := by
    rw [show u - b = -(I * u) by rw [hbv, hu2]; ring, hσ, sigma_neg, norm_neg, ← hσ, hIu]
  have h2 : ‖σ (u + b)‖ = Real.exp (π / 2) * ‖σ u‖ := by
    have hmem : ((1 : ℝ) : ℂ) ∈ lattice ((1 : ℝ) : ℂ) I := h.mem_periodPair.1 L.ω₁_mem_lattice
    rw [show u + b = I * u + ((1 : ℝ) : ℂ) by rw [hbv, hu2, ofReal_one]; ring, hσ,
      h.norm_sigma_add _ hmem, ← hσ, hIu]
    have h3 : ‖I * u + ((1 : ℝ) : ℂ)‖ ^ 2 - ‖I * u‖ ^ 2 = 1 := by
      rw [hu2, ofReal_one, Complex.sq_norm, Complex.sq_norm]
      norm_num [Complex.normSq_apply]
    rw [h3, mul_one]
  have hσu : ‖σ u‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ← hLσ]
    exact L.weierstrassSigma_ne_zero hum
  have hn := congrArg norm hp
  rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, norm_real,
    Real.norm_of_nonneg he.le, h1, h2] at hn
  have h4 : e * ‖σ b‖ ^ 2 = Real.exp (π / 2) := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hσu) ?_
    linear_combination -hn
  have hse : √e = 2 * arcConst 4 := by
    rw [harc]
    ring
  have harc0 : 0 < arcConst 4 := by
    rw [harc]
    have := Real.sqrt_pos.2 he
    positivity
  have h5 : e = (2 * arcConst 4) ^ 2 := by rw [← hse, Real.sq_sqrt he.le]
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [div_pow, ← h5, ← Real.exp_natCast_mul, eq_div_iff he.ne', mul_comm, h4]
  congr 1
  push_cast
  ring

/-- The modulus of `σ` at the centre of a triangle. -/
theorem norm_sigma_center_triangular :
    ‖sigma triangularLattice (center 6 triSide)‖ ^ 3 =
      Real.exp (π / √3) * triSide ^ 3 / (16 * arcConst 6 ^ 3) := by
  have h := IsParam.triangular
  set L := h.periodPair
  obtain ⟨e, he, heq, hode⟩ := h.exists_weierstrassP_half
  have harc := h.arcConst_eq heq
  change ‖sigma (lattice (triSide : ℂ) (exp (π / 3 * I))) (center 6 triSide)‖ ^ 3 = _
  set σ := sigma (lattice (triSide : ℂ) (exp (π / 3 * I))) with hσ
  set b := center 6 triSide with hbdef
  have hLσ : L.weierstrassSigma = σ := funext h.weierstrassSigma_periodPair
  have hbm : b ∉ L.lattice := fun hc ↦ h.center_notMem (h.mem_periodPair.1 hc)
  have hdup := sigma_two_mul L hbm
  rw [hLσ] at hdup
  have h3b : 3 * b ∈ lattice (triSide : ℂ) (exp (π / 3 * I)) := three_mul_center_six_mem
  have h2b : ‖σ (2 * b)‖ = Real.exp (π / √3) * ‖σ b‖ := by
    rw [show 2 * b = -b + 3 * b by ring, hσ, h.norm_sigma_add _ h3b, sigma_neg, norm_neg,
      norm_neg]
    congr 2
    rw [show -b + 3 * b = 2 * b by ring, norm_mul, mul_pow, hbdef, norm_center_six_sq,
      Complex.norm_two]
    have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp
    ring
  have hP' : ‖℘'[L] b‖ = 2 * √e ^ 3 := by
    have h1 := hode b h.center_notMem
    rw [show ℘[h.periodPair] b = 0 from h.weierstrassP_center] at h1
    have h2 := congrArg norm h1
    norm_num [norm_pow, abs_of_pos he] at h2
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h2, mul_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt he.le]
    norm_num
  have hσb : ‖σ b‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ← hLσ]
    exact L.weierstrassSigma_ne_zero hbm
  have hn := congrArg norm hdup
  rw [norm_mul, norm_neg, norm_pow, h2b, hP'] at hn
  have h4 : 2 * √e ^ 3 * ‖σ b‖ ^ 3 = Real.exp (π / √3) := by
    refine mul_right_cancel₀ hσb ?_
    linear_combination -hn
  have hd := h.pos
  have hse : √e = 2 * arcConst 6 / triSide := by
    rw [harc]
    field_simp
  have harc0 : 0 < arcConst 6 := by
    rw [harc]
    have := Real.sqrt_pos.2 he
    positivity
  rw [← h4, hse]
  field_simp
  ring

end VoltageDrop
