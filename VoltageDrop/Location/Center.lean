/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Location.Square
public import VoltageDrop.Location.Triangle

/-!
# The maximum voltage drop occurs at the centres of the cells

End of Section 6. See `blueprint/D_location.md`.

## Implementation notes

The symmetry `u (-z) = u z` is obtained from the isometry `z ↦ -z` of the lattice, not as a power
of the rotation by `α`. The quadratic form of the second derivative is treated in real coordinates.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d ε : ℝ} {α : ℂ} {u : ℂ → ℝ}

/-- A point of the triangle outside the pad at `0` is between the pads. -/
private theorem mem_region_of_mem_tile (h : IsParam q d α) (hεd : ε < d / 2) {z : ℂ}
    (hz : z ∈ tile q d) (h0 : ε < ‖z‖) : z ∈ region (lattice d α) ε := by
  refine mem_region_iff.2 fun a ha ↦ ?_
  rcases eq_or_ne a 0 with rfl | ha0
  · rwa [sub_zero]
  · exact hεd.trans_le (h.half_le_norm_sub_of_mem_tile hz ha ha0)

private theorem center_re : (center q d).re = d / 2 := by simp [center, -Complex.ofReal_tan]

private theorem center_im : (center q d).im = Real.tan (π / q) * (d / 2) := by
  simp [center, -Complex.ofReal_tan, mul_comm]

private theorem center_mem_tile (h : IsParam q d α) : center q d ∈ tile q d := by
  have ht := h.tan_pos
  have hd := h.pos
  refine ⟨?_, ?_, ?_⟩
  · rw [center_im]; positivity
  · rw [center_im, center_re]
  · rw [center_re]

/-- The centre of the cell is between the pads. -/
theorem IsParam.center_mem_region (h : IsParam q d α) (hεd : ε < d / 2) :
    center q d ∈ region (lattice d α) ε := by
  refine mem_region_of_mem_tile h hεd (center_mem_tile h) (hεd.trans_le ?_)
  exact center_re.symm.le.trans (re_le_norm _)

/-- A quadratic form in the plane of trace `1` which is invariant under a rotation by an angle
different from `0` and `π` is half the square of the norm. -/
private theorem eq_half_of_invariant {p r m c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (htr : p + r = 1) (h1 : c ^ 2 * p + 2 * c * s * m + s ^ 2 * r = p)
    (h2 : (c - s) ^ 2 * p + 2 * (c - s) * (s + c) * m + (s + c) ^ 2 * r = p + 2 * m + r) :
    p = 1 / 2 ∧ r = 1 / 2 ∧ m = 0 := by
  have e1 : s * (r - p) + 2 * c * m = 0 := by
    refine (mul_eq_zero.1 (?_ : s * (s * (r - p) + 2 * c * m) = 0)).resolve_left hs
    linear_combination h1 - p * hcs
  have e2 : c * (r - p) - 2 * s * m = 0 := by
    refine (mul_eq_zero.1 (?_ : s * (c * (r - p) - 2 * s * m) = 0)).resolve_left hs
    linear_combination h2 / 2 - ((p + r) / 2 + m) * hcs
  have e3 : r - p = 0 := by linear_combination s * e1 + c * e2 - (r - p) * hcs
  have e4 : m = 0 := by
    have h3 : c * m = 0 := by linear_combination e1 / 2 - (s / 2) * e3
    have h4 : s * m = 0 := by linear_combination -e2 / 2 + (c / 2) * e3
    linear_combination c * h3 + s * h4 - m * hcs
  exact ⟨by linarith, by linarith, e4⟩

/-- The second derivative of the solution at a point fixed by a symmetry `z ↦ a z + c`, `a² ≠ 1`,
of the set of centres. -/
private theorem snd_fderiv_of_rotation {P : Set ℂ} (hu : IsVoltage P ε u) (hP : LocFinite P)
    (hne : P.Nonempty) (hε : 0 < ε) (a : Circle) (ha : (a : ℂ) ^ 2 ≠ 1) {b c : ℂ}
    (hfix : a * b + c = b) (hT : ∀ z, a * z + c ∈ P ↔ z ∈ P) (hb : b ∈ region P ε) (v : ℂ) :
    fderiv ℝ (fderiv ℝ u) b v v = ‖v‖ ^ 2 / 2 := by
  set H := fderiv ℝ (fderiv ℝ u) b with hH
  have hinv : ∀ e w : ℂ, H (a * e) (a * w) = H e w := by
    intro e w
    have hline : Tendsto (fun s : ℝ ↦ b + s • e) (𝓝 0) (𝓝 b) := by
      have : Continuous fun s : ℝ ↦ b + s • e := by fun_prop
      exact this.tendsto' 0 b (by simp)
    have heq : (fun s : ℝ ↦ fderiv ℝ u (b + s • (a * e)) (a * w)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ fderiv ℝ u (b + s • e) w := by
      filter_upwards [hline.eventually ((hP.isOpen_region ε).mem_nhds hb)] with s hs
      have := hu.fderiv_isometry hP hne hε (rotation a) c
        (fun z ↦ by rw [rotation_apply]; exact hT z) hs w
      rw [rotation_apply, rotation_apply] at this
      rw [← this]
      congr 2
      rw [mul_add, mul_smul_comm, add_right_comm, hfix]
    exact (hu.hasDerivAt_fderiv_line hP hb (a * e) (a * w)).unique
      ((hu.hasDerivAt_fderiv_line hP hb e w).congr_of_eventuallyEq heq)
  have hsymm : H I 1 = H 1 I :=
    ((hu.contDiffAt hP hb 2).isSymmSndFDerivAt (by simp)).eq I 1
  have htr : H 1 1 + H I I = 1 := by
    rw [← hu.laplacian_eq b hb]
    simp [hH, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      iteratedFDeriv_two_apply]
  have hdec : ∀ x y : ℝ, H (x • (1 : ℂ) + y • I) (x • (1 : ℂ) + y • I) =
      x ^ 2 * H 1 1 + 2 * x * y * H 1 I + y ^ 2 * H I I := fun x y ↦ by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]
    ring
  have hz : ∀ z : ℂ, z = z.re • (1 : ℂ) + z.im • I := fun z ↦ by
    apply Complex.ext <;> simp
  set k := (a : ℂ).re
  set s := (a : ℂ).im
  have hks : k ^ 2 + s ^ 2 = 1 := by
    have := Circle.normSq_coe a
    rw [normSq_apply] at this
    linear_combination this
  have hs : s ≠ 0 := by
    intro hs
    refine ha ?_
    have : (a : ℂ) = k := Complex.ext (by simp [k]) (by simpa using hs)
    rw [this]
    rw [hs] at hks
    exact_mod_cast (by linear_combination hks : k ^ 2 = 1)
  have h1 := hinv 1 1
  have h2 := hinv (1 + I) (1 + I)
  have e1 : (a : ℂ) * 1 = k • (1 : ℂ) + s • I := by rw [mul_one]; exact hz _
  have e2 : (a : ℂ) * (1 + I) = (k - s) • (1 : ℂ) + (s + k) • I := by
    apply Complex.ext <;> simp [k, s, mul_add, sub_eq_add_neg]
  have e3 : (1 : ℂ) + I = (1 : ℝ) • (1 : ℂ) + (1 : ℝ) • I := by simp
  rw [e1, hdec] at h1
  rw [e2, e3, hdec, hdec] at h2
  obtain ⟨p1, p2, p3⟩ := eq_half_of_invariant hks hs htr h1 (by linear_combination h2)
  conv_lhs => rw [hz v]
  rw [hdec, p1, p2, p3, Complex.sq_norm, normSq_apply]
  ring

/-- At the centre `b` of a cell the second derivative of the solution in every direction is
`1 / 2`. -/
theorem IsVoltage.iteratedFDeriv_center (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) (v : ℂ) :
    iteratedFDeriv ℝ 2 u (center q d) ![v, v] = ‖v‖ ^ 2 / 2 := by
  have hP := h.locFinite
  have hne : (lattice (d : ℂ) α).Nonempty := ⟨0, zero_mem_lattice⟩
  have hb := h.center_mem_region hεd
  obtain ⟨a, ha, hab, haP⟩ : ∃ a : Circle, (a : ℂ) ^ 2 ≠ 1 ∧
      center q d - (a : ℂ) * center q d ∈ lattice d α ∧
      ∀ z : ℂ, (a : ℂ) * z ∈ lattice d α ↔ z ∈ lattice d α := by
    have hα : α ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.2 h.norm_eq_one
    have hprim := h.isPrimitiveRoot
    cases h with
    | square =>
      refine ⟨⟨I, hα⟩, ?_, ?_, fun z ↦ IsParam.square.mul_mem_iff⟩
      · exact hprim.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num)
      · rw [← neg_sub]; exact neg_mem_lattice_iff.2 I_mul_center_sub_mem
    | triangular =>
      set β := exp (π / 3 * I)
      refine ⟨⟨β, hα⟩ ^ 2, ?_, ?_, fun z ↦ ?_⟩
      · change (β ^ 2) ^ 2 ≠ 1
        rw [← pow_mul]
        exact hprim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      · change center 6 triSide - β ^ 2 * center 6 triSide ∈ _
        have hs := exp_mul_center_add_mem
        have e : center 6 triSide - β ^ 2 * center 6 triSide =
            (β * center 6 triSide + center 6 triSide) +
              -(β * (β * center 6 triSide + center 6 triSide)) := by ring
        rw [e]
        exact add_mem_lattice hs
          (neg_mem_lattice_iff.2 (IsParam.triangular.mul_mem_iff.2 hs))
      · change β ^ 2 * z ∈ _ ↔ _
        rw [pow_two, mul_assoc, IsParam.triangular.mul_mem_iff, IsParam.triangular.mul_mem_iff]
  rw [iteratedFDeriv_two_apply]
  exact snd_fderiv_of_rotation hu hP hne hε a ha (c := center q d - (a : ℂ) * center q d)
    (by ring) (fun z ↦ (add_mem_lattice_iff hab).trans (haP z)) hb v

/-- The derivatives of the solution in the directions `1` and `i` are nonpositive in the
triangle. -/
private theorem fderiv_nonpos_tile (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) {z : ℂ} (hz : z ∈ region (lattice d α) ε)
    (hzT : z ∈ tile q d) : fderiv ℝ u z 1 ≤ 0 ∧ fderiv ℝ u z I ≤ 0 := by
  cases h with
  | square =>
    have e : lattice ((1 : ℝ) : ℂ) I = squareLattice := by simp [squareLattice]
    rw [e] at hu hz
    obtain ⟨h0, h1, h2⟩ := mem_tile_four.1 hzT
    exact ⟨hu.fderiv_one_nonpos_square hε hεd hz (h0.trans h1) h2 h0 (h1.trans h2),
      hu.fderiv_I_nonpos_square hε hεd hz (h0.trans h1) h2 h0 (h1.trans h2)⟩
  | triangular =>
    exact ⟨hu.fderiv_one_nonpos_triangular hε hεd hz hzT,
      hu.fderiv_I_nonpos_triangular hε hεd hz hzT⟩

/-- The solution decreases along a segment between the pads on which its derivative in the
direction of the segment is nonpositive. -/
private theorem antitoneOn_line {P : Set ℂ} (hu : IsVoltage P ε u) (hP : LocFinite P)
    {z e : ℂ} {a b : ℝ} (hmem : ∀ s ∈ Icc a b, z + s • e ∈ region P ε)
    (hder : ∀ s ∈ Icc a b, fderiv ℝ u (z + s • e) e ≤ 0) :
    AntitoneOn (fun s : ℝ ↦ u (z + s • e)) (Icc a b) := by
  have hd : ∀ s ∈ Icc a b,
      HasDerivAt (fun s : ℝ ↦ u (z + s • e)) (fderiv ℝ u (z + s • e) e) s := by
    intro s hs
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add z
    have hf := (hu.contDiffAt hP (hmem s hs) 1).differentiableAt one_ne_zero
    exact hf.hasFDerivAt.comp_hasDerivAt s hline
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hder s (interior_subset hs))

/-- The solution is not constant on a segment parallel to the imaginary axis which ends at the
centre. -/
private theorem not_eqOn_center (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) {l : ℝ} (hl : l < 0)
    (hc : ∀ s ∈ Ioo l 0, u (center q d + s • I) = u (center q d)) : False := by
  have hP := h.locFinite
  have hb := h.center_mem_region hεd
  set b := center q d
  have hline : Tendsto (fun s : ℝ ↦ b + s • I) (𝓝 0) (𝓝 b) := by
    have : Continuous fun s : ℝ ↦ b + s • I := by fun_prop
    exact this.tendsto' 0 b (by simp)
  set F : ℝ → ℝ := fun s ↦ fderiv ℝ u (b + s • I) I
  have hF0 : ∀ᶠ s in 𝓝[<] (0 : ℝ), F s = 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), b + s • I ∈ region (lattice d α) ε :=
      hline.eventually ((hP.isOpen_region ε).mem_nhds hb)
    filter_upwards [Ioo_mem_nhdsLT hl, h1.filter_mono nhdsWithin_le_nhds] with s hs hsΩ
    have hd : HasDerivAt (fun s : ℝ ↦ u (b + s • I)) (F s) s := by
      have hl' : HasDerivAt (fun s : ℝ ↦ b + s • I) I s := by
        simpa using ((hasDerivAt_id s).smul_const I).const_add b
      exact ((hu.contDiffAt hP hsΩ 1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
        s hl'
    have he : (fun s : ℝ ↦ u (b + s • I)) =ᶠ[𝓝 s] fun _ ↦ u b := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hc t ht
    exact hd.unique ((hasDerivAt_const s (u b)).congr_of_eventuallyEq he)
  have hFd : HasDerivAt F (1 / 2) 0 := by
    have h2 := hu.iteratedFDeriv_center h hε hεd I
    rw [iteratedFDeriv_two_apply, norm_I, one_pow] at h2
    exact (hu.hasDerivAt_fderiv_line hP hb I I).congr_deriv h2
  have hz : F 0 = 0 :=
    tendsto_nhds_unique (hFd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hF0.mono fun s hs ↦ hs.symm))
  have h3 : Tendsto (fun t : ℝ ↦ t⁻¹ • (F (0 + t) - F 0)) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hF0.mono fun s hs ↦ by simp [hs, hz])
  have := tendsto_nhds_unique hFd.tendsto_slope_zero_left h3
  norm_num at this

/-- Every point between the pads is equivalent to a point of the triangle. -/
private theorem exists_mem_tile_region (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) {z : ℂ} (hz : z ∈ region (lattice d α) ε) :
    ∃ z' ∈ tile q d, z' ∈ region (lattice d α) ε ∧ u z' = u z ∧
      (z' = center q d →
        z - center q d ∈ lattice d α ∨ z + center q d ∈ lattice d α) := by
  classical
  obtain ⟨z', hzT, hinv, hc⟩ := h.exists_mem_tile z
  have h1 : ∀ w, ∀ l ∈ lattice d α,
      (w + l ∈ region (lattice d α) ε ↔ w ∈ region (lattice d α) ε) := fun w l hl ↦
    mem_region_isometry_iff (LinearIsometryEquiv.refl ℝ ℂ) l (fun x ↦ add_mem_lattice_iff hl)
  have h2 : ∀ w, (α * w ∈ region (lattice d α) ε ↔ w ∈ region (lattice d α) ε) := by
    intro w
    obtain ⟨a, ha⟩ : ∃ a : Circle, (a : ℂ) = α :=
      ⟨⟨α, mem_sphere_zero_iff_norm.2 h.norm_eq_one⟩, rfl⟩
    have := mem_region_isometry_iff (P := lattice d α) (ε := ε) (rotation a) 0 (z := w)
      (fun x ↦ by rw [add_zero, rotation_apply, ha]; exact h.mul_mem_iff)
    rwa [add_zero, rotation_apply, ha] at this
  have h3 : ∀ w, (conj w ∈ region (lattice d α) ε ↔ w ∈ region (lattice d α) ε) := by
    intro w
    have := mem_region_isometry_iff (P := lattice d α) (ε := ε) conjLIE 0 (z := w)
      (fun x ↦ by rw [add_zero, conjLIE_apply]; exact h.conj_mem_iff)
    rwa [add_zero, conjLIE_apply] at this
  have hmem : z' ∈ region (lattice d α) ε := by
    have := hinv (fun w ↦ w ∈ region (lattice d α) ε) (fun w l hl ↦ propext (h1 w l hl))
      (fun w ↦ propext (h2 w)) (fun w ↦ propext (h3 w))
    exact this ▸ hz
  have hval := hinv (fun w ↦ if w ∈ region (lattice d α) ε then u w else 0)
    (fun w l hl ↦ by
      by_cases hw : w ∈ region (lattice d α) ε
      · rw [ite_eq_left hw, ite_eq_left ((h1 w l hl).2 hw), hu.add_lattice h hε hw hl]
      · rw [ite_eq_right hw, ite_eq_right (mt (h1 w l hl).1 hw)])
    (fun w ↦ by
      by_cases hw : w ∈ region (lattice d α) ε
      · rw [ite_eq_left hw, ite_eq_left ((h2 w).2 hw), hu.mul_param h hε hw]
      · rw [ite_eq_right hw, ite_eq_right (mt (h2 w).1 hw)])
    (fun w ↦ by
      by_cases hw : w ∈ region (lattice d α) ε
      · rw [ite_eq_left hw, ite_eq_left ((h3 w).2 hw), hu.conj_param h hε hw]
      · rw [ite_eq_right hw, ite_eq_right (mt (h3 w).1 hw)])
  rw [ite_eq_left hmem, ite_eq_left hz] at hval
  exact ⟨z', hzT, hmem, hval, hc⟩

/-- In the triangle `tile q d` the voltage is minimal at the centre `b`, and only there. -/
theorem IsVoltage.center_lt (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) {z : ℂ} (hz : z ∈ region (lattice d α) ε) (hzT : z ∈ tile q d)
    (hne : z ≠ center q d) : u (center q d) < u z := by
  have hP := h.locFinite
  have ht := h.tan_pos
  have := h.pos
  obtain ⟨hy0, hyx, hx⟩ := hzT
  set t := Real.tan (π / q) with htdef
  have hx0 : 0 ≤ z.re := nonneg_of_mul_nonneg_right (hy0.trans hyx) ht
  have hyd : z.im ≤ t * (d / 2) := hyx.trans (mul_le_mul_of_nonneg_left hx ht.le)
  have hnorm : ε < ‖z‖ := by
    have := mem_region_iff.1 hz 0 zero_mem_lattice
    rwa [sub_zero] at this
  -- the horizontal segment
  have hH : ∀ s ∈ Icc z.re (d / 2), (z.im : ℂ) * I + s • (1 : ℂ) ∈ tile q d ∧
      (z.im : ℂ) * I + s • (1 : ℂ) ∈ region (lattice d α) ε := by
    intro s hs
    have hre : ((z.im : ℂ) * I + s • (1 : ℂ)).re = s := by simp
    have him : ((z.im : ℂ) * I + s • (1 : ℂ)).im = z.im := by simp
    have hmem : (z.im : ℂ) * I + s • (1 : ℂ) ∈ tile q d := by
      refine ⟨by rw [him]; exact hy0, ?_, by rw [hre]; exact hs.2⟩
      rw [him, hre]
      exact hyx.trans (mul_le_mul_of_nonneg_left hs.1 ht.le)
    refine ⟨hmem, mem_region_of_mem_tile h hεd hmem (hnorm.trans_le ?_)⟩
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, hre, him]
    have := mul_self_le_mul_self hx0 hs.1
    linarith
  -- the vertical segment
  have hV : ∀ s ∈ Icc z.im (t * (d / 2)), ((d / 2 : ℝ) : ℂ) + s • I ∈ tile q d ∧
      ((d / 2 : ℝ) : ℂ) + s • I ∈ region (lattice d α) ε := by
    intro s hs
    have hre : (((d / 2 : ℝ) : ℂ) + s • I).re = d / 2 := by
      simp [-Complex.ofReal_div]
    have him : (((d / 2 : ℝ) : ℂ) + s • I).im = s := by
      simp [-Complex.ofReal_div]
    have hmem : ((d / 2 : ℝ) : ℂ) + s • I ∈ tile q d :=
      ⟨by rw [him]; exact hy0.trans hs.1, by rw [him, hre]; exact hs.2, hre.le⟩
    refine ⟨hmem, mem_region_of_mem_tile h hεd hmem (hεd.trans_le ?_)⟩
    exact hre.symm.le.trans (re_le_norm _)
  have aH := antitoneOn_line hu hP (fun s hs ↦ (hH s hs).2)
    fun s hs ↦ (fderiv_nonpos_tile h hu hε hεd (hH s hs).2 (hH s hs).1).1
  have aV := antitoneOn_line hu hP (fun s hs ↦ (hV s hs).2)
    fun s hs ↦ (fderiv_nonpos_tile h hu hε hεd (hV s hs).2 (hV s hs).1).2
  set z₁ : ℂ := ((d / 2 : ℝ) : ℂ) + z.im • I with hz₁
  have e1 : (z.im : ℂ) * I + z.re • (1 : ℂ) = z := by
    rw [Complex.real_smul, mul_one, add_comm, re_add_im]
  have e2 : (z.im : ℂ) * I + (d / 2) • (1 : ℂ) = z₁ := by
    rw [hz₁, Complex.real_smul, Complex.real_smul, mul_one, add_comm]
  have e3 : ((d / 2 : ℝ) : ℂ) + (t * (d / 2)) • I = center q d := by
    apply Complex.ext
    · simp [center_re, -Complex.ofReal_div, -Complex.ofReal_mul]
    · simp [center_im, ← htdef, -Complex.ofReal_div, -Complex.ofReal_mul]
  have h1 : u z₁ ≤ u z := by
    have := aH (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
    simpa only [e1, e2] using this
  have h2 : u (center q d) ≤ u z₁ := by
    have := aV (left_mem_Icc.2 hyd) (right_mem_Icc.2 hyd) hyd
    simpa only [e3] using this
  refine lt_of_le_of_ne (h2.trans h1) fun heq ↦ ?_
  rcases hyd.lt_or_eq with hlt | heq'
  · refine not_eqOn_center h hu hε hεd (l := z.im - t * (d / 2)) (by linarith) fun s hs ↦ ?_
    have hs' : t * (d / 2) + s ∈ Icc z.im (t * (d / 2)) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have e4 : center q d + s • I = ((d / 2 : ℝ) : ℂ) + (t * (d / 2) + s) • I := by
      rw [add_smul, ← add_assoc, e3]
    rw [e4]
    refine le_antisymm ?_ ?_
    · have := aV (left_mem_Icc.2 hyd) hs' hs'.1
      exact this.trans (h1.trans heq.symm.le)
    · have := aV hs' (right_mem_Icc.2 hyd) hs'.2
      simpa only [e3] using this
  · refine hne (Complex.ext ?_ ?_)
    · rw [center_re]
      exact le_antisymm hx (le_of_mul_le_mul_left (heq' ▸ hyx) ht)
    · rw [center_im, ← htdef, heq']

/-- **Section 6.** The voltage is minimal at the centre of the cell. -/
theorem IsVoltage.center_le (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) {z : ℂ} (hz : z ∈ region (lattice d α) ε) :
    u (center q d) ≤ u z := by
  obtain ⟨z', hzT, hmem, hval, -⟩ := exists_mem_tile_region h hu hε hz
  rw [← hval]
  rcases eq_or_ne z' (center q d) with rfl | hne
  · exact le_rfl
  · exact (hu.center_lt h hε hεd hmem hzT hne).le

/-- **Section 6.** The voltage is minimal only at the centres of the cells. -/
theorem IsVoltage.eq_center_iff (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) {z : ℂ} (hz : z ∈ region (lattice d α) ε) :
    u z = u (center q d) ↔
      z - center q d ∈ lattice d α ∨ z + center q d ∈ lattice d α := by
  have hb := h.center_mem_region hεd
  constructor
  · intro heq
    obtain ⟨z', hzT, hmem, hval, hc⟩ := exists_mem_tile_region h hu hε hz
    refine hc (by_contra fun hne ↦ ?_)
    exact (hu.center_lt h hε hεd hmem hzT hne).ne (heq.symm.trans hval.symm)
  · have hT : ∀ w, LinearIsometryEquiv.neg ℝ w + 0 ∈ lattice (d : ℂ) α ↔ w ∈ lattice (d : ℂ) α :=
      fun w ↦ by
        rw [add_zero]
        exact neg_mem_lattice_iff
    have hnb : -center q d ∈ region (lattice d α) ε := by
      have := (mem_region_isometry_iff (ε := ε) _ 0 hT).2 hb
      rwa [add_zero] at this
    have hval : u (-center q d) = u (center q d) := by
      have := hu.apply_isometry h.locFinite ⟨0, zero_mem_lattice⟩ hε _ 0 hT (subset_closure hb)
      rwa [add_zero] at this
    rintro (hl | hl)
    · have e : z = center q d + (z - center q d) := by ring
      rw [e]
      exact hu.add_lattice h hε hb hl
    · have e : z = -center q d + (z + center q d) := by ring
      rw [e, hu.add_lattice h hε hnb hl, hval]

end VoltageDrop
