/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Location.Derivative
public import VoltageDrop.Location.Tile

/-!
# The triangular lattice: signs of the derivatives

The Claim of Section 6. The paper proves the positivity of the derivative along the medians by a
continuation in the radius of the pads. Here it is proved directly for each radius, with the minimum
principle in the triangle `tile 6 d`; the second part of the argument, in the region bounded by two
medians, is the one of the paper. See `blueprint/D_location.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {ε : ℝ} {u : ℂ → ℝ}

/-- The part of the triangle outside the pads. -/
private def cell (ε : ℝ) : Set ℂ := tile 6 triSide ∩ {z | ε ≤ ‖z‖}

private theorem mem_cell {z : ℂ} (hzT : z ∈ tile 6 triSide)
    (hz : z ∈ region triangularLattice ε) : z ∈ cell ε ∩ region triangularLattice ε := by
  refine ⟨⟨hzT, ?_⟩, hz⟩
  have := mem_region_iff.1 hz 0 zero_mem_lattice
  rw [sub_zero] at this
  exact this.le

/-- The minimum principle in the triangle: it is enough to check that the function
`∂_v u + δ p` has no negative minimum. -/
private theorem fderiv_nonneg_tile (hu : IsVoltage triangularLattice ε u) (hε : 0 < ε)
    (hε' : ε < triSide / 2) {v : ℂ} {p : ℂ → ℝ} (hp : Continuous p)
    (hp0 : ∀ z ∈ tile 6 triSide, 0 ≤ p z) (hv : ∀ z ∈ tile 6 triSide, ⟪z, v⟫_ℝ ≤ 0)
    (hmin : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ tile 6 triSide, z ∈ region triangularLattice ε →
      fderiv ℝ u z v + δ * p z < 0 →
      ¬IsMinOn (fun w ↦ fderiv ℝ u w v + δ * p w) (cell ε ∩ region triangularLattice ε) z) :
    ∀ z ∈ tile 6 triSide, z ∈ region triangularLattice ε → 0 ≤ fderiv ℝ u z v := by
  have h := IsParam.triangular
  have far : ∀ z ∈ tile 6 triSide, ∀ a ∈ triangularLattice, a ≠ 0 → ε < ‖z - a‖ :=
    fun z hz a ha ha0 ↦ hε'.trans_le (h.half_le_norm_sub_of_mem_tile hz ha ha0)
  intro z hzT hz
  refine hu.fderiv_nonneg_of_forall_not_isMinOn h.locFinite hε
    (h.two_mul_lt_norm_sub hε') (K := cell ε)
    (h.isCompact_tile.inter_right (isClosed_le continuous_const continuous_norm))
    (fun w hw a ha ↦ ?_) hp (fun w hw ↦ hp0 w hw.1) (fun w hw a ha hwa ↦ ?_) ?_ z
    (mem_cell hzT hz)
  · rcases eq_or_ne a 0 with rfl | ha0
    · rw [sub_zero]; exact hw.2
    · exact (far w hw.1 a ha ha0).le
  · rcases eq_or_ne a 0 with rfl | ha0
    · rw [sub_zero]; exact hv w hw.1
    · exact absurd hwa (far w hw.1 a ha ha0).ne'
  · filter_upwards [hmin] with δ hδ w hw
    exact hδ w hw.1.1 hw.2

private theorem triSide_mem : (triSide : ℂ) ∈ triangularLattice := ⟨1, 0, by simp⟩

private theorem exp_pi_div_three : exp (π / 3 * I) = 1 / 2 + √3 / 2 * I := by
  rw [show (π / 3 * I : ℂ) = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- The unit vector along the median. -/
private def tVec : ℂ := ⟨√3 / 2, 1 / 2⟩

/-- The unit normal to the median which points into the triangle. -/
private def nVec : ℂ := ⟨1 / 2, -(√3 / 2)⟩

private theorem mul_conj_tVec : exp (π / 3 * I) * conj tVec = tVec := by
  rw [exp_pi_div_three]
  apply Complex.ext <;> simp [tVec] <;> ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private theorem mul_conj_nVec : exp (π / 3 * I) * conj nVec = -nVec := by
  rw [exp_pi_div_three]
  apply Complex.ext <;> simp [nVec] <;> ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

private theorem one_eq_tVec_nVec : (1 : ℂ) = (√3 / 2) • tVec + (1 / 2 : ℝ) • nVec := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [tVec, nVec]
  · linear_combination (-1 / 4 : ℝ) * hs
  · ring

private theorem I_eq_tVec_nVec : I = (1 / 2 : ℝ) • tVec - (√3 / 2) • nVec := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [tVec, nVec]
  · ring
  · linear_combination (-1 / 4 : ℝ) * hs

/-- A point of the median is a multiple of the unit vector along the median. -/
private theorem eq_smul_tVec {z : ℂ} (hz : z.im = z.re / √3) : z = (2 * z.re / √3) • tVec := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  apply Complex.ext <;> simp [tVec, hz] <;> field_simp

private theorem mul_conj_median {z : ℂ} (hz : z.im = z.re / √3) :
    exp (π / 3 * I) * conj z = z := by
  conv_rhs => rw [eq_smul_tVec hz, ← mul_conj_tVec]
  conv_lhs => rw [eq_smul_tVec hz]
  rw [Complex.real_smul, map_mul, conj_ofReal, Complex.real_smul, mul_left_comm]

/-- On the median the derivative normal to the median vanishes. -/
private theorem fderiv_nVec_eq_zero (hu : IsVoltage triangularLattice ε u) (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ region triangularLattice ε) (hm : z.im = z.re / √3) : fderiv ℝ u z nVec = 0 := by
  have h := hu.fderiv_mul_conj IsParam.triangular hε hz nVec
  rw [mul_conj_median hm, mul_conj_nVec, map_neg] at h
  linarith

/-- On the median the derivative in the direction `1` is a positive multiple of the derivative
along the median. -/
private theorem fderiv_one_median (hu : IsVoltage triangularLattice ε u) (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ region triangularLattice ε) (hm : z.im = z.re / √3) :
    fderiv ℝ u z 1 = √3 / 2 * fderiv ℝ u z tVec := by
  conv_lhs => rw [one_eq_tVec_nVec]
  rw [map_add, map_smul, map_smul, fderiv_nVec_eq_zero hu hε hz hm, smul_zero, add_zero,
    smul_eq_mul]

/-- The second derivatives of the solution in the directions along and normal to the median. -/
private theorem snd_fderiv_median (hu : IsVoltage triangularLattice ε u) (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ region triangularLattice ε) (hm : z.im = z.re / √3) :
    let H := fderiv ℝ (fderiv ℝ u) z
    H tVec nVec = 0 ∧ H nVec tVec = 0 ∧ H tVec tVec + H nVec nVec = 1 := by
  intro H
  have hP := IsParam.triangular.locFinite
  have hO : IsOpen (region triangularLattice ε) := hP.isOpen_region ε
  have h1 : H tVec nVec = 0 := by
    have hline : Tendsto (fun s : ℝ ↦ z + s • tVec) (𝓝 0) (𝓝 z) := by
      have : Continuous fun s : ℝ ↦ z + s • tVec := by fun_prop
      simpa using this.tendsto 0
    have h0 : (fun s : ℝ ↦ fderiv ℝ u (z + s • tVec) nVec) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hline.eventually (hO.mem_nhds hz)] with s hs
      refine fderiv_nVec_eq_zero hu hε hs ?_
      have h3 : (√3 : ℝ) ≠ 0 := by positivity
      simp [tVec, hm]
      field_simp
    exact (hu.hasDerivAt_fderiv_line IsParam.triangular.locFinite hz tVec nVec).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0)
  have hsymm : IsSymmSndFDerivAt ℝ u z :=
    (hu.contDiffAt hP hz 2).isSymmSndFDerivAt (by simp)
  refine ⟨h1, (hsymm.eq nVec tVec).trans h1, ?_⟩
  have hΔ := hu.laplacian_eq z hz
  have hsum : Δ u z = H 1 1 + H I I := by
    simp [H, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      iteratedFDeriv_two_apply]
  have ht : tVec = (√3 / 2) • (1 : ℂ) + (1 / 2 : ℝ) • I := by
    apply Complex.ext <;> simp [tVec]
  have hn : nVec = (1 / 2 : ℝ) • (1 : ℂ) - (√3 / 2) • I := by
    apply Complex.ext <;> simp [nVec]
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [hsum] at hΔ
  rw [ht, hn]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  linear_combination hΔ + ((H 1 1 + H I I) / 4) * hs

/-- The case of the median in the first step: the function `-∂₁u + δ (d² - y²)` has no negative
minimum on the median. -/
private theorem not_isMinOn_median (hu : IsVoltage triangularLattice ε u) (hε : 0 < ε) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ * triSide < 1 / 4) {z : ℂ} (hz : z ∈ region triangularLattice ε)
    (hm : z.im = z.re / √3) (hy : 0 < z.im) (hx : z.re < triSide / 2)
    (hmin : IsMinOn (fun w ↦ fderiv ℝ u w (-1) + δ * (triSide ^ 2 - (w.im - 0) ^ 2))
      (cell ε ∩ region triangularLattice ε) z) : False := by
  set f : ℂ → ℝ := fun w ↦ fderiv ℝ u w (-1) + δ * (triSide ^ 2 - (w.im - 0) ^ 2) with hf
  set H := fderiv ℝ (fderiv ℝ u) z with hH
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hO : IsOpen (region triangularLattice ε) :=
    IsParam.triangular.locFinite.isOpen_region ε
  have hder : ∀ e : ℂ, HasDerivAt (fun s : ℝ ↦ f (z + s • e))
      (H e (-1) + δ * -(2 * z.im * e.im)) 0 := by
    intro e
    have h1 : HasDerivAt (fun s : ℝ ↦ (z + s • e).im) e.im 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e.im).const_add z.im
    have h2 := (((h1.sub_const 0).pow 2).const_sub (triSide ^ 2)).const_mul δ
    refine ((hu.hasDerivAt_fderiv_line IsParam.triangular.locFinite hz e (-1)).add h2)
      |>.congr_deriv ?_
    simp [hH]
  have hline : ∀ e : ℂ, ∀ᶠ s : ℝ in 𝓝 0, z + s • e ∈ region triangularLattice ε := by
    intro e
    have : Continuous fun s : ℝ ↦ z + s • e := by fun_prop
    exact (this.tendsto' 0 z (by simp)).eventually (hO.mem_nhds hz)
  have hre : ∀ e : ℂ, ∀ᶠ s : ℝ in 𝓝 0, (z + s • e).re < triSide / 2 ∧ 0 < (z + s • e).im := by
    intro e
    have c : Continuous fun s : ℝ ↦ z + s • e := by fun_prop
    exact (((continuous_re.comp c).tendsto' 0 z.re (by simp)).eventually_lt_const hx).and
      (((continuous_im.comp c).tendsto' 0 z.im (by simp)).eventually_const_lt hy)
  have hle : ∀ e : ℂ, ∀ s : ℝ, z + s • e ∈ region triangularLattice ε →
      (z + s • e).re < triSide / 2 → 0 < (z + s • e).im →
      (z + s • e).im ≤ (z + s • e).re / √3 → f z ≤ f (z + s • e) := fun e s a b c g ↦
    hmin (mem_cell (mem_tile_six.2 ⟨c.le, g, b.le⟩) a)
  have him : ∀ s : ℝ, (z + s • tVec).im = (z + s • tVec).re / √3 := fun s ↦ by
    simp [tVec, hm]; field_simp
  have ht : H tVec (-1) + δ * -(2 * z.im * tVec.im) = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (hder tVec)
    filter_upwards [hline tVec, hre tVec] with s a b
    simpa using hle tVec s a b.1 b.2 (him s).le
  have hn : 0 ≤ H nVec (-1) + δ * -(2 * z.im * nVec.im) := by
    refine ge_of_tendsto (hder nVec).tendsto_slope_zero_right ?_
    filter_upwards [(hline nVec).filter_mono nhdsWithin_le_nhds,
      (hre nVec).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s a b (c : 0 < s)
    have := hle nVec s a b.1 b.2 (by
      rw [le_div_iff₀ h3]
      have e1 : z.im * √3 = z.re := by rw [hm]; field_simp
      simp [nVec]
      nlinarith)
    rw [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 c.le) (by linarith)
  obtain ⟨htn, hnt, htr⟩ := snd_fderiv_median hu hε hz hm
  rw [← hH] at htn hnt htr
  have hv : (-1 : ℂ) = -((√3 / 2) • tVec + (1 / 2 : ℝ) • nVec) := by rw [← one_eq_tVec_nVec]
  rw [hv] at ht hn
  simp only [map_neg, map_add, map_smul, smul_eq_mul, htn, hnt] at ht hn
  have et : tVec.im = 1 / 2 := rfl
  have en : nVec.im = -(√3 / 2) := rfl
  rw [et] at ht
  rw [en] at hn
  have hyd : z.im < triSide / 2 := by
    have h1 : z.im ≤ z.re := by
      rw [hm]
      refine div_le_self ?_ (Real.one_le_sqrt.2 (by norm_num))
      rw [hm] at hy
      exact ((div_pos_iff_of_pos_right h3).1 hy).le
    linarith
  have hδy : δ * z.im < 1 / 8 := by
    have := mul_lt_mul_of_pos_left hyd hδ
    linarith
  have hHt : √3 * H tVec tVec = -(2 * (δ * z.im)) := by linear_combination (-2 : ℝ) * ht
  have hHt' : H tVec tVec = -(2 * (δ * z.im)) * √3 / 3 := by
    linear_combination (√3 / 3) * hHt - (H tVec tVec / 3) * hs
  have h4 : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have h5 : 0 < δ * z.im := mul_pos hδ hy
  nlinarith [mul_lt_mul_of_pos_left h4 h5]

/-- **Section 6, triangular lattice**: in the triangle `tile 6 d` the voltage decreases in the
direction of the side of the triangle of pads. -/
theorem IsVoltage.fderiv_one_nonpos_triangular (hu : IsVoltage triangularLattice ε u) (hε : 0 < ε)
    (hε' : ε < triSide / 2) {z : ℂ} (hz : z ∈ region triangularLattice ε)
    (hzT : z ∈ tile 6 triSide) : fderiv ℝ u z 1 ≤ 0 := by
  have h := IsParam.triangular
  have hd := h.pos
  have h3 : (0 : ℝ) < √3 := by positivity
  have hP := h.locFinite
  have hT : ∀ w ∈ tile 6 triSide, w.im ≤ w.re := fun w hw ↦ by
    obtain ⟨a, b, -⟩ := mem_tile_six.1 hw
    have : 0 ≤ w.re := by
      have := a.trans b
      rwa [le_div_iff₀ h3, zero_mul] at this
    exact b.trans (div_le_self this (Real.one_le_sqrt.2 (by norm_num)))
  have key := fderiv_nonneg_tile hu hε hε' (v := -1)
    (p := fun w ↦ triSide ^ 2 - (w.im - 0) ^ 2) (by fun_prop)
    (fun w hw ↦ by
      obtain ⟨a, -, b⟩ := mem_tile_six.1 hw
      have := hT w hw
      nlinarith)
    (fun w hw ↦ by
      obtain ⟨a, -, -⟩ := mem_tile_six.1 hw
      have := hT w hw
      simp [Complex.inner]
      linarith)
    (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (4 * triSide) by positivity)]
        with δ ⟨hδ, hδ'⟩
      have hδd : δ * triSide < 1 / 4 := by
        rw [lt_div_iff₀ (by positivity)] at hδ'
        linarith
      intro w hwT hw hneg hmin
      obtain ⟨hw0, hw1, hw2⟩ := mem_tile_six.1 hwT
      rcases hw2.eq_or_lt with hx | hx
      · have hs : -conj w + triSide = w := Complex.ext (by simp [hx]; ring) (by simp)
        have h0 := hu.fderiv_neg_conj_add h hε triSide_mem hw 1
        rw [hs, map_one, map_neg] at h0
        have := hT w hwT
        rw [map_neg, sub_zero] at hneg
        have : 0 ≤ δ * (triSide ^ 2 - w.im ^ 2) := mul_nonneg hδ.le (by nlinarith)
        linarith
      rcases hw1.lt_or_eq with hm | hm
      swap
      · refine not_isMinOn_median hu hε hδ hδd hw hm (hw0.lt_of_ne fun h0 ↦ ?_) hx hmin
        have hre : w.re = 0 := by
          rw [← h0] at hm
          exact (div_eq_zero_iff.1 hm.symm).resolve_right h3.ne'
        have : w = 0 := Complex.ext hre h0.symm
        have h1 := mem_region_iff.1 hw 0 zero_mem_lattice
        rw [this] at h1
        simp at h1
        linarith
      refine hu.not_isLocalMin_fderiv_add hP hw (-1) hδ (triSide ^ 2) 0 imCLM (by simp) ?_
      have hU : IsOpen (region triangularLattice ε ∩ ({y | y.re < triSide / 2} ∩
          ({y | y.im < y.re / √3} ∩ {y | -(y.re / √3) < y.im}))) :=
        (hP.isOpen_region ε).inter ((isOpen_lt continuous_re continuous_const).inter
          ((isOpen_lt continuous_im (continuous_re.div_const _)).inter
            (isOpen_lt (continuous_re.div_const _).neg continuous_im)))
      filter_upwards [hU.mem_nhds ⟨hw, hx, hm,
        show -(w.re / √3) < w.im from by
          have : -(w.re / √3) < 0 := neg_lt_zero.2 (hw0.trans_lt hm)
          linarith⟩]
      rintro y ⟨hy, hyx : y.re < triSide / 2, hym : y.im < y.re / √3,
        hym' : -(y.re / √3) < y.im⟩
      change fderiv ℝ u w (-1) + δ * (triSide ^ 2 - (w.im - 0) ^ 2) ≤
        fderiv ℝ u y (-1) + δ * (triSide ^ 2 - (y.im - 0) ^ 2)
      rcases le_or_gt 0 y.im with hy0 | hy0
      · exact hmin (mem_cell (mem_tile_six.2 ⟨hy0, hym.le, hyx.le⟩) hy)
      have hc : conj y ∈ region triangularLattice ε := by
        have := h.neg_conj_add_mem_region zero_mem_lattice
          (h.neg_conj_add_mem_region zero_mem_lattice hy)
        have hmem := (mem_region_isometry_iff (ε := ε) (P := triangularLattice) conjLIE 0
          (fun x ↦ by rw [add_zero, conjLIE_apply]; exact h.conj_mem_iff)).2 hy
        rwa [add_zero, conjLIE_apply] at hmem
      have hd' : fderiv ℝ u (conj y) (-1) = fderiv ℝ u y (-1) := by
        have := hu.fderiv_isometry hP ⟨0, zero_mem_lattice⟩ hε conjLIE 0
          (fun x ↦ by rw [add_zero, conjLIE_apply]; exact h.conj_mem_iff) hy (-1)
        rwa [add_zero, conjLIE_apply, conjLIE_apply, map_neg conj, map_one] at this
      have : fderiv ℝ u w (-1) + δ * (triSide ^ 2 - (w.im - 0) ^ 2) ≤
          fderiv ℝ u (conj y) (-1) + δ * (triSide ^ 2 - ((conj y).im - 0) ^ 2) :=
        hmin (mem_cell (mem_tile_six.2 ⟨by rw [conj_im]; linarith,
          by rw [conj_im, conj_re]; linarith, by rw [conj_re]; exact hyx.le⟩) hc)
      rw [hd', conj_im] at this
      simpa using this)
  have := key z hzT hz
  rw [map_neg] at this
  linarith

/-- The derivative along the median is nonpositive: the gradient points to the vertex. -/
theorem IsVoltage.fderiv_center_nonpos_triangular (hu : IsVoltage triangularLattice ε u)
    (hε : 0 < ε) (hε' : ε < triSide / 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hz : t * center 6 triSide ∈ region triangularLattice ε) :
    fderiv ℝ u (t * center 6 triSide) (center 6 triSide) ≤ 0 := by
  have h := IsParam.triangular
  have : (0 : ℝ) < √3 := by positivity
  have hd := h.pos
  have hbre : (center 6 triSide).re = triSide / 2 := by simp [center]
  have hbim : (center 6 triSide).im = triSide / 2 / √3 := by
    have e : (√3)⁻¹ = √3 / 3 := by rw [Real.sqrt_div_self', one_div]
    simp [center, Real.tan_pi_div_six, div_eq_mul_inv _ √3, e]
  set z : ℂ := t * center 6 triSide with hzdef
  have hre : z.re = t * (triSide / 2) := by rw [hzdef, re_ofReal_mul, hbre]
  have him : z.im = z.re / √3 := by
    rw [hre, hzdef, im_ofReal_mul, hbim]; ring
  have hzT : z ∈ tile 6 triSide := by
    refine mem_tile_six.2 ⟨?_, him.le, ?_⟩
    · rw [him, hre]; positivity
    · rw [hre]; exact mul_le_of_le_one_left (by positivity) h1
  have h1x := hu.fderiv_one_nonpos_triangular hε hε' hz hzT
  rw [fderiv_one_median hu hε hz him] at h1x
  have ht : fderiv ℝ u z tVec ≤ 0 := nonpos_of_mul_nonpos_right h1x (by positivity)
  have hbm : (center 6 triSide).im = (center 6 triSide).re / √3 := by rw [hbre, hbim]
  conv_lhs => arg 2; rw [eq_smul_tVec hbm]
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by rw [hbre]; positivity) ht

/-- **Section 6, triangular lattice**: in the triangle `tile 6 d` the voltage decreases in the
direction orthogonal to the side. -/
theorem IsVoltage.fderiv_I_nonpos_triangular (hu : IsVoltage triangularLattice ε u) (hε : 0 < ε)
    (hε' : ε < triSide / 2) {z : ℂ} (hz : z ∈ region triangularLattice ε)
    (hzT : z ∈ tile 6 triSide) : fderiv ℝ u z I ≤ 0 := by
  have h := IsParam.triangular
  have := h.pos
  have h3 : (0 : ℝ) < √3 := by positivity
  have hP := h.locFinite
  have hx0 : ∀ w ∈ tile 6 triSide, 0 ≤ w.re := fun w hw ↦ by
    obtain ⟨a, b, -⟩ := mem_tile_six.1 hw
    have := a.trans b
    rwa [le_div_iff₀ h3, zero_mul] at this
  have hp : ∀ w ∈ tile 6 triSide, 0 < triSide ^ 2 - (w.re - triSide / 2) ^ 2 := fun w hw ↦ by
    have := hx0 w hw
    have := (mem_tile_six.1 hw).2.2
    nlinarith
  have key := fderiv_nonneg_tile hu hε hε' (v := -I)
    (p := fun w ↦ triSide ^ 2 - (w.re - triSide / 2) ^ 2) (by fun_prop)
    (fun w hw ↦ (hp w hw).le)
    (fun w hw ↦ by
      have := (mem_tile_six.1 hw).1
      simp [Complex.inner]
      linarith)
    (by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      intro w hwT hw hneg hmin
      obtain ⟨hw0, hw1, hw2⟩ := mem_tile_six.1 hwT
      have hδp := mul_pos hδ (hp w hwT)
      rcases hw0.eq_or_lt with hy | hy
      · have hs : conj w = w := Complex.ext (by simp) (by simp [← hy])
        have h0 := hu.fderiv_isometry hP ⟨0, zero_mem_lattice⟩ hε conjLIE 0
          (fun x ↦ by rw [add_zero, conjLIE_apply]; exact h.conj_mem_iff) hw I
        rw [add_zero, conjLIE_apply, conjLIE_apply, hs, conj_I, map_neg] at h0
        rw [map_neg] at hneg
        linarith
      rcases hw1.lt_or_eq with hm | hm
      swap
      · have h1x := hu.fderiv_one_nonpos_triangular hε hε' hw hwT
        rw [fderiv_one_median hu hε hw hm] at h1x
        have ht : fderiv ℝ u w tVec ≤ 0 := nonpos_of_mul_nonpos_right h1x (by positivity)
        have hI : fderiv ℝ u w I = 1 / 2 * fderiv ℝ u w tVec := by
          conv_lhs => rw [I_eq_tVec_nVec]
          rw [map_sub, map_smul, map_smul, fderiv_nVec_eq_zero hu hε hw hm, smul_zero,
            sub_zero, smul_eq_mul]
        rw [map_neg] at hneg
        linarith
      refine hu.not_isLocalMin_fderiv_add hP hw (-I) hδ (triSide ^ 2) (triSide / 2) reCLM
        (by simp) ?_
      have hU : IsOpen (region triangularLattice ε ∩ ({y | 0 < y.im} ∩
          ({y | y.im < y.re / √3} ∩ {y | y.im < (triSide - y.re) / √3}))) :=
        (hP.isOpen_region ε).inter ((isOpen_lt continuous_const continuous_im).inter
          ((isOpen_lt continuous_im (continuous_re.div_const _)).inter
            (isOpen_lt continuous_im ((continuous_const.sub continuous_re).div_const _))))
      have hm' : w.im < (triSide - w.re) / √3 :=
        hm.trans_le (by gcongr; linarith)
      filter_upwards [hU.mem_nhds ⟨hw, hy, hm, hm'⟩]
      rintro y ⟨hyr, hy0 : 0 < y.im, hym : y.im < y.re / √3, hym' : y.im < (triSide - y.re) / √3⟩
      change fderiv ℝ u w (-I) + δ * (triSide ^ 2 - (w.re - triSide / 2) ^ 2) ≤
        fderiv ℝ u y (-I) + δ * (triSide ^ 2 - (y.re - triSide / 2) ^ 2)
      rcases le_or_gt y.re (triSide / 2) with hyx | hyx
      · exact hmin (mem_cell (mem_tile_six.2 ⟨hy0.le, hym.le, hyx⟩) hyr)
      have hre : (-conj y + triSide).re = triSide - y.re := by
        simp only [add_re, neg_re, conj_re, ofReal_re]; ring
      have him : (-conj y + triSide).im = y.im := by simp
      have hd' := hu.fderiv_neg_conj_add h hε triSide_mem hyr (-I)
      have e : -conj (-I) = -I := by simp
      rw [e] at hd'
      have : fderiv ℝ u w (-I) + δ * (triSide ^ 2 - (w.re - triSide / 2) ^ 2) ≤
          fderiv ℝ u (-conj y + triSide) (-I) +
            δ * (triSide ^ 2 - ((-conj y + triSide).re - triSide / 2) ^ 2) :=
        hmin (mem_cell (mem_tile_six.2 ⟨by rw [him]; exact hy0.le, by rw [him, hre]; exact hym'.le,
          by rw [hre]; linarith⟩) (h.neg_conj_add_mem_region triSide_mem hyr))
      rw [hd', hre] at this
      convert this using 3
      ring)
  have := key z hzT hz
  rw [map_neg] at this
  linarith

end VoltageDrop
