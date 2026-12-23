/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Hexagon.Lattice
public import VoltageDrop.Bounds
public import VoltageDrop.Values.Gamma

/-!
# The voltage drop at the centre of a hexagon

Section 5 of the paper, with an explicit constant in the error term. See `blueprint/H_hexagon.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {ε : ℝ} {u : ℂ → ℝ}

/-- `|√2 β| = √2`. -/
private lemma norm_kappa : ‖(√2 : ℂ) * exp (π / 6 * I)‖ = √2 := by
  have h : (π / 6 : ℂ) = ((π / 6 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h,
    norm_exp_ofReal_mul_I, mul_one]

/-- The Laplacian after a multiplication by a complex number `c ≠ 0`. -/
private lemma laplacian_comp_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℝ) (z : ℂ) :
    Δ (fun w ↦ f (c * w)) z = ‖c‖ ^ 2 * Δ f (c * z) := by
  let L : ℂ ≃L[ℝ] ℂ :=
    ((LinearEquiv.smulOfUnit (Units.mk0 c hc)).restrictScalars ℝ).toContinuousLinearEquiv
  have hL : ∀ w, L w = c * w := fun w ↦ rfl
  have key := L.iteratedFDerivWithin_comp_right (𝕜 := ℝ) f uniqueDiffOn_univ
    (x := z) (mem_univ _) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at key
  have hfun : (fun w ↦ f (c * w)) = f ∘ L := rfl
  have hc' : c = c.re • (1 : ℂ) + c.im • I := by
    apply Complex.ext <;> simp
  have hcI : c * I = (-c.im) • (1 : ℂ) + c.re • I := by
    apply Complex.ext <;> simp
  have h1 : (fun i ↦ (L : ℂ →L[ℝ] ℂ) (![1, 1] i)) = ![c, c] := by
    ext i; fin_cases i <;> simp [hL]
  have h2 : (fun i ↦ (L : ℂ →L[ℝ] ℂ) (![I, I] i)) = ![c * I, c * I] := by
    ext i; fin_cases i <;> simp [hL]
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, hfun, key,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, h1, h2, hL,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set D := fderiv ℝ (fderiv ℝ f) (c * z)
  have e1 : D c c = D (c.re • 1 + c.im • I) (c.re • 1 + c.im • I) := by rw [← hc']
  have e2 : D (c * I) (c * I) =
      D ((-c.im) • 1 + c.re • I) ((-c.im) • 1 + c.re • I) := by rw [← hcI]
  rw [e1, e2, Complex.sq_norm, Complex.normSq_apply]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The triangular lattice is closed. -/
private lemma isClosed_triangularLattice : IsClosed triangularLattice := by
  have h := (IsParam.triangular.locFinite).isOpen_region 0
  rw [← isOpen_compl_iff]
  simpa [region, closedBall_zero, triangularLattice] using h

/-- The lattice `BR` is closed. -/
private lemma isClosed_blackRed : IsClosed (lattice hexSide (exp (π / 3 * I))) := by
  have h : lattice hexSide (exp (π / 3 * I)) =
      (fun w : ℂ ↦ (√(3 / 2) : ℝ) * w) ⁻¹' triangularLattice := by
    ext w; exact mem_blackRed_iff
  rw [h]
  exact isClosed_triangularLattice.preimage (continuous_const_mul _)

/-- The points near a given point are not in `BR`, except possibly the point itself. -/
private lemma eventually_notMem_blackRed (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ lattice hexSide (exp (π / 3 * I)) := by
  by_cases hz : z ∈ lattice hexSide (exp (π / 3 * I))
  · refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [ball_mem_nhds z hexSide_pos] with w hw hne hmem
    have hsub : w - z ∈ lattice hexSide (exp (π / 3 * I)) := by
      rw [sub_eq_add_neg]
      exact add_mem_lattice hmem (neg_mem_lattice_iff.2 hz)
    have := hexSide_le_norm_of_mem hsub (sub_ne_zero.2 hne)
    rw [mem_ball, dist_eq_norm] at hw
    linarith
  · exact eventually_nhdsWithin_of_eventually_nhds (isClosed_blackRed.isOpen_compl.mem_nhds hz)

/-- The difference of the two functions of Lemma 2 outside `BR`. -/
private lemma contDiffAt_diff {z : ℂ} (hz : z ∉ lattice hexSide (exp (π / 3 * I))) :
    ContDiffAt ℝ 2 (fun w ↦ potential triangularLattice ((√(3 / 2) : ℝ) * w) -
        potential triangularLattice ((√2 * exp (π / 6 * I))⁻¹ * w)) z ∧
      Δ (fun w ↦ potential triangularLattice ((√(3 / 2) : ℝ) * w) -
        potential triangularLattice ((√2 * exp (π / 6 * I))⁻¹ * w)) z = 1 := by
  set a : ℂ := ((√(3 / 2) : ℝ) : ℂ) with ha
  set c : ℂ := (√2 * exp (π / 6 * I))⁻¹ with hc
  have h1 : a * z ∉ triangularLattice := fun h ↦ hz (mem_blackRed_iff.2 h)
  have h2 : c * z ∉ triangularLattice := by
    intro h
    rw [hc, inv_mul_eq_div] at h
    exact hz (redLattice_subset (mem_redLattice_iff.2 h))
  have ha0 : a ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hc0 : c ≠ 0 := inv_ne_zero kappa_ne
  have hna : ‖a‖ ^ 2 = 3 / 2 := by
    rw [ha, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have hnc : ‖c‖ ^ 2 = 1 / 2 := by
    rw [hc, norm_inv, norm_kappa, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have d1 : ContDiffAt ℝ 2 (fun w ↦ potential triangularLattice (a * w)) z :=
    (IsParam.triangular.contDiffAt_potential h1).comp z (contDiffAt_const.mul contDiffAt_id)
  have d2 : ContDiffAt ℝ 2 (fun w ↦ potential triangularLattice (c * w)) z :=
    (IsParam.triangular.contDiffAt_potential h2).comp z (contDiffAt_const.mul contDiffAt_id)
  refine ⟨d1.sub d2, ?_⟩
  have e1 : Δ (potential triangularLattice) (a * z) = 1 :=
    IsParam.triangular.laplacian_potential h1
  have e2 : Δ (potential triangularLattice) (c * z) = 1 :=
    IsParam.triangular.laplacian_potential h2
  rw [show (fun w ↦ potential triangularLattice (a * w) - potential triangularLattice (c * w)) =
      (fun w ↦ potential triangularLattice (a * w)) -
        fun w ↦ potential triangularLattice (c * w) from rfl,
    d1.laplacian_sub d2, laplacian_comp_mul ha0, laplacian_comp_mul hc0, e1, e2, hna, hnc]
  norm_num

/-- The value of the difference of the two functions of Lemma 2 near the origin. -/
private lemma exists_smooth_near_zero :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g 0 ∧ g 0 = -(Real.log 3 / (4 * π)) ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w = potential triangularLattice ((√(3 / 2) : ℝ) * w) -
        potential triangularLattice ((√2 * exp (π / 6 * I))⁻¹ * w) := by
  have hd : (triSide : ℂ) ≠ 0 := ofReal_ne_zero.2 IsParam.triangular.pos.ne'
  obtain ⟨s, hs, hs0, hσ⟩ := exists_sigma_eq_mul hd IsParam.triangular.im_pos
  set a : ℂ := ((√(3 / 2) : ℝ) : ℂ) with ha
  set c : ℂ := (√2 * exp (π / 6 * I))⁻¹ with hc
  have ha0 : a ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hc0 : c ≠ 0 := inv_ne_zero kappa_ne
  have hna : ‖a‖ = √(3 / 2) := by
    rw [ha, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnc : ‖c‖ = (√2)⁻¹ := by
    rw [hc, norm_inv, norm_kappa]
  have hlog : ∀ b : ℂ, ContDiffAt ℝ 2 (fun w ↦ Real.log ‖s (b * w)‖) 0 := by
    intro b
    have h : AnalyticAt ℂ (fun w ↦ s (b * w)) 0 :=
      (hs.comp (differentiable_id.const_mul b)).analyticAt 0
    exact (h.harmonicAt_log_norm (by simp [hs0])).1
  refine ⟨fun w ↦ ‖w‖ ^ 2 / 4 - 1 / (2 * π) *
    (Real.log 3 / 2 + Real.log ‖s (a * w)‖ - Real.log ‖s (c * w)‖), ?_, ?_, ?_⟩
  · exact ((contDiff_norm_sq ℝ).contDiffAt.div_const 4).sub
      (contDiffAt_const.mul ((contDiffAt_const.add (hlog a)).sub (hlog c)))
  · simp [hs0]
    ring
  have hne : ∀ b : ℂ, ∀ᶠ w in 𝓝[≠] (0 : ℂ), s (b * w) ≠ 0 := by
    intro b
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have h : ContinuousAt (fun w ↦ s (b * w)) 0 :=
      (hs.continuous.comp (continuous_const_mul b)).continuousAt
    exact h.eventually_ne (by simp [hs0])
  filter_upwards [hne a, hne c, self_mem_nhdsWithin] with w h1 h2 h0
  have h0' : w ≠ 0 := h0
  have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0'
  have hL : ∀ b : ℂ, b ≠ 0 → s (b * w) ≠ 0 →
      Real.log ‖sigma triangularLattice (b * w)‖ =
        Real.log ‖b‖ + Real.log ‖w‖ + Real.log ‖s (b * w)‖ := by
    intro b hb hsb
    have h : sigma triangularLattice (b * w) = b * w * s (b * w) := hσ _
    rw [h, norm_mul, norm_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hb) hw)
      (norm_ne_zero_iff.2 hsb), Real.log_mul (norm_ne_zero_iff.2 hb) hw]
  have h3 : Real.log ‖a‖ - Real.log ‖c‖ = Real.log 3 / 2 := by
    rw [← Real.log_div (norm_ne_zero_iff.2 ha0) (norm_ne_zero_iff.2 hc0), hna, hnc,
      div_inv_eq_mul, ← Real.sqrt_mul (by norm_num),
      show (3 / 2 * 2 : ℝ) = 3 by norm_num, Real.log_sqrt (by norm_num)]
  simp only [potential, hL a ha0 h1, hL c hc0 h2]
  rw [norm_mul, norm_mul, hna, hnc, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num), ← h3, hna, hnc]
  ring

/-- The function `v` of Section 5: periodicity. -/
private lemma periodic_of_formula {v : ℂ → ℝ} {c : ℝ} (hR : ∀ z ∈ redLattice, v z = c)
    (hP : ∀ z ∈ hexagonalVertices, v z = 0)
    (hout : ∀ z ∉ lattice hexSide (exp (π / 3 * I)),
      v z = potential triangularLattice ((√(3 / 2) : ℝ) * z) -
        potential triangularLattice (z / (√2 * exp (π / 6 * I))))
    (z l : ℂ) (hl : l ∈ redLattice) : v (z + l) = v z := by
  have hRl : z + l ∈ redLattice ↔ z ∈ redLattice := by
    rw [redLattice] at hl ⊢
    exact add_mem_lattice_iff hl
  by_cases h1 : z ∈ redLattice
  · rw [hR z h1, hR _ (hRl.2 h1)]
  by_cases h2 : z ∈ hexagonalVertices
  · rw [hP z h2, hP _ ((add_mem_hexagonalVertices_iff hl).2 h2)]
  have h3 : z ∉ lattice hexSide (exp (π / 3 * I)) := fun h ↦ h2 ⟨h, h1⟩
  have h4 : z + l ∉ lattice hexSide (exp (π / 3 * I)) :=
    fun h ↦ h3 ((add_mem_lattice_iff (redLattice_subset hl)).1 h)
  rw [hout z h3, hout _ h4]
  have e1 : potential triangularLattice ((√(3 / 2) : ℝ) * (z + l)) =
      potential triangularLattice ((√(3 / 2) : ℝ) * z) := by
    rw [mul_add]
    exact IsParam.triangular.potential_add (fun h ↦ h3 (mem_blackRed_iff.2 h))
      (mem_blackRed_iff.1 (redLattice_subset hl))
  have e2 : potential triangularLattice ((z + l) / (√2 * exp (π / 6 * I))) =
      potential triangularLattice (z / (√2 * exp (π / 6 * I))) := by
    rw [add_div]
    exact IsParam.triangular.potential_add (fun h ↦ h1 (mem_redLattice_iff.2 h))
      (mem_redLattice_iff.1 hl)
  rw [e1, e2]

/-- A function periodic with respect to `R` and continuous outside the vertices is bounded away
from them. -/
private lemma bounded_of_periodic {v : ℂ → ℝ} (hv : ∀ z ∉ hexagonalVertices, ContinuousAt v z)
    (hper : ∀ z, ∀ l ∈ redLattice, v (z + l) = v z) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ z, (∀ a ∈ hexagonalVertices, ε ≤ ‖z - a‖) → |v z| ≤ C := by
  set K : Set ℂ := closedBall 0 (√2 * triSide) ∩
    ⋂ a ∈ hexagonalVertices, {z | ε ≤ ‖z - a‖}
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun a _ ↦ isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn v K := by
    intro z hz
    refine (hv z fun hmem ↦ ?_).continuousWithinAt
    have h := mem_iInter₂.1 hz.2 z hmem
    rw [mem_ofPred_eq, sub_self, norm_zero] at h
    linarith
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun z hz ↦ ?_⟩
  set κ : ℂ := √2 * exp (π / 6 * I) with hκ
  have hκ0 : κ ≠ 0 := kappa_ne
  have hnorm : ‖κ‖ = √2 := norm_kappa
  obtain ⟨l, hl, hle⟩ := IsParam.triangular.exists_norm_sub_le (z / κ)
  have hlR : κ * l ∈ redLattice := by
    rw [mem_redLattice_iff, ← hκ, mul_div_cancel_left₀ l hκ0]
    exact hl
  have hmem : z - κ * l ∈ K := by
    refine ⟨?_, mem_iInter₂.2 fun a ha ↦ ?_⟩
    · rw [mem_closedBall_zero_iff, show z - κ * l = κ * (z / κ - l) by field_simp, norm_mul,
        hnorm]
      gcongr
    · change ε ≤ ‖z - κ * l - a‖
      rw [sub_sub, add_comm]
      exact hz _ ((add_mem_hexagonalVertices_iff hlR).2 ha)
  have h := hC _ hmem
  have hv' : v (z - κ * l) = v z := by
    conv_rhs => rw [← sub_add_cancel z (κ * l)]
    rw [hper _ _ hlR]
  rwa [hv', Real.norm_eq_abs] at h

/-- The function `v` of Section 5, without the constants `c_ε` and `d_ε`:
`v(z) = h(z / √(2/3)) - h(z / (√2 β))`, where `h` is the function of Lemma 2 for the triangular
lattice. The singularities at the points of `R` are removable, and the value at the origin is
`-log 3 / (4π)`. -/
theorem exists_hexagonal_function :
    ∃ v : ℂ → ℝ, (∀ z ∉ hexagonalVertices, ContDiffAt ℝ 2 v z ∧ Δ v z = 1) ∧
      (∀ z ∉ lattice hexSide (exp (π / 3 * I)),
        v z = potential triangularLattice ((√(3 / 2) : ℝ) * z) -
          potential triangularLattice (z / (√2 * exp (π / 6 * I)))) ∧
      v 0 = -(Real.log 3 / (4 * π)) ∧ (∀ z, ∀ l ∈ redLattice, v (z + l) = v z) ∧
      ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ z, (∀ a ∈ hexagonalVertices, ε ≤ ‖z - a‖) → |v z| ≤ C := by
  classical
  set F : ℂ → ℝ := fun z ↦ potential triangularLattice ((√(3 / 2) : ℝ) * z) -
    potential triangularLattice ((√2 * exp (π / 6 * I))⁻¹ * z)
  set v : ℂ → ℝ := fun z ↦ if z ∈ redLattice then -(Real.log 3 / (4 * π))
    else if z ∈ hexagonalVertices then 0 else F z with hv
  have hR : ∀ z ∈ redLattice, v z = -(Real.log 3 / (4 * π)) := fun z h ↦ ite_eq_left h
  have hP : ∀ z ∈ hexagonalVertices, v z = 0 := fun z h ↦ by
    simp only [hv, ite_eq_right h.2, ite_eq_left h]
  have hout : ∀ z ∉ lattice hexSide (exp (π / 3 * I)), v z = F z := fun z h ↦ by
    simp only [hv, ite_eq_right (mt (@redLattice_subset z) h),
      ite_eq_right (fun hm : z ∈ hexagonalVertices ↦ h hm.1)]
  have hout' : ∀ z ∉ lattice hexSide (exp (π / 3 * I)),
      v z = potential triangularLattice ((√(3 / 2) : ℝ) * z) -
        potential triangularLattice (z / (√2 * exp (π / 6 * I))) := fun z h ↦ by
    rw [hout z h, div_eq_inv_mul z]
  have hper := periodic_of_formula hR hP hout'
  obtain ⟨g, hg, hg0, hgF⟩ := exists_smooth_near_zero
  -- near the origin `v` is the smooth function `g`
  have hvg : v =ᶠ[𝓝 0] g := by
    have h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), v w = g w := by
      filter_upwards [hgF, eventually_notMem_blackRed 0] with w h1 h2
      rw [hout w h2, h1]
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with w hw
    by_cases h0 : w = 0
    · rw [h0, hg0, hR 0 zero_mem_redLattice]
    · exact hw h0
  have hsmooth : ∀ z ∉ hexagonalVertices, ContDiffAt ℝ 2 v z := by
    intro z hz
    by_cases hBR : z ∈ lattice hexSide (exp (π / 3 * I))
    · have hzR : z ∈ redLattice := by_contra fun h ↦ hz ⟨hBR, h⟩
      have h0 : ContDiffAt ℝ 2 v (z - z) := by
        rw [sub_self]; exact hg.congr_of_eventuallyEq hvg
      refine (ContDiffAt.comp (f := fun w : ℂ ↦ w - z) z h0
        (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ ?_)
      change v w = v (w - z)
      conv_lhs => rw [← sub_add_cancel w z]
      exact hper _ _ hzR
    · exact (contDiffAt_diff hBR).1.congr_of_eventuallyEq
        ((isClosed_blackRed.isOpen_compl.eventually_mem hBR).mono hout)
  have hlap : ∀ z ∉ hexagonalVertices, Δ v z = 1 := by
    intro z hz
    have hcont : ContinuousAt (Δ v) z := by
      have h := (hsmooth z hz).continuousAt_iteratedFDeriv (k := 2) le_rfl
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      exact (((continuous_eval_const _).continuousAt).comp h).add
        (((continuous_eval_const _).continuousAt).comp h)
    have h1 : ∀ᶠ w in 𝓝[≠] z, Δ v w = 1 := by
      filter_upwards [eventually_notMem_blackRed z] with w hw
      have hev : v =ᶠ[𝓝 w] F :=
        (isClosed_blackRed.isOpen_compl.eventually_mem hw).mono hout
      rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
      exact (contDiffAt_diff hw).2
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h1.mono fun w hw ↦ hw.symm))
  exact ⟨v, fun z hz ↦ ⟨hsmooth z hz, hlap z hz⟩, hout', hR 0 zero_mem_redLattice, hper,
    fun ε hε ↦ bounded_of_periodic (fun z hz ↦ (hsmooth z hz).continuousAt) hper hε⟩

/-- The problem (2.1) has a solution in the hexagonal arrangement. -/
theorem exists_isVoltage_hexagonal (hε : 0 < ε) : ∃ u, IsVoltage hexagonalVertices ε u := by
  obtain ⟨v, hv, -, -, -, hb⟩ := exists_hexagonal_function
  have hnot : ∀ z ∈ closure (region hexagonalVertices ε), z ∉ hexagonalVertices := by
    intro z hz hmem
    have h0 := le_norm_sub_of_mem_closure hz z hmem
    rw [sub_self, norm_zero] at h0
    exact absurd h0 (not_le.2 hε)
  obtain ⟨C, hC⟩ := hb ε hε
  exact locFinite_hexagonalVertices.exists_isVoltage ⟨_, hexSide_mem_hexagonalVertices⟩ hε
    (v := v) (fun z hz ↦ (hv z (hnot z (subset_closure hz))).1.contDiffWithinAt)
    (fun z hz ↦ (hv z (hnot z (subset_closure hz))).2)
    (fun z hz ↦ (hv z (hnot z hz)).1.continuousAt.continuousWithinAt)
    ⟨C, fun z hz ↦ hC z (le_norm_sub_of_mem_closure hz)⟩

/-- On the circle of radius `ε` around a vertex `a`, the second term of `v` is the function `h`
at a distance `ε / √2` from the centre of a triangle. -/
private lemma exists_potential_div_eq (hε' : ε < hexSide / 2) {a z : ℂ}
    (ha : a ∈ hexagonalVertices) (hz : ‖z - a‖ = ε) :
    ∃ ζ' : ℂ, ‖ζ'‖ = ε / √2 ∧
      potential triangularLattice (z / (√2 * exp (π / 6 * I))) =
        potential triangularLattice (center 6 triSide + ζ') := by
  set κ : ℂ := √2 * exp (π / 6 * I)
  set b : ℂ := center 6 triSide with hb
  set ζ : ℂ := z - a with hζ
  change ‖ζ‖ = ε at hz
  have hε : 0 ≤ ε := hz ▸ norm_nonneg ζ
  have hnorm : ‖κ‖ = √2 := norm_kappa
  have hzz : z = a + ζ := by rw [hζ]; ring
  have hbn : ‖b‖ = hexSide / √2 := norm_center_eq
  have hsmall : ε / √2 < ‖b‖ / 2 := by
    rw [hbn, div_right_comm]
    gcongr
  have htri : ‖b‖ < triSide * (2 / 3) := by
    have h1 : ‖b‖ ^ 2 = triSide ^ 2 / 3 := by
      rw [hb, norm_center_six_sq, triSide_sq]; field_simp
    have h2 := IsParam.triangular.pos
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith [pow_pos h2 2])
  obtain ⟨ζ', hζ', hpot⟩ : ∃ ζ' : ℂ, ‖ζ'‖ = ε / √2 ∧
      potential triangularLattice (z / κ) = potential triangularLattice (b + ζ') := by
    obtain ⟨σ, hσ, hlmem⟩ : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ a / κ - σ * b ∈ triangularLattice := by
      rcases center_mem_of_mem_hexagonalVertices ha with h | h
      · exact ⟨1, Or.inl rfl, by rwa [one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rwa [neg_one_mul, sub_neg_eq_add]⟩
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
    have hσn : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
    have hn : ‖σ * (ζ / κ)‖ = ε / √2 := by rw [norm_mul, hσn, one_mul, norm_div, hz, hnorm]
    refine ⟨σ * (ζ / κ), hn, ?_⟩
    have hnot : σ * (b + σ * (ζ / κ)) ∉ triangularLattice := by
      have hnv : ‖σ * (b + σ * (ζ / κ))‖ = ‖b + σ * (ζ / κ)‖ := by rw [norm_mul, hσn, one_mul]
      intro h
      have h0 : σ * (b + σ * (ζ / κ)) ≠ 0 := by
        rw [← norm_ne_zero_iff, hnv]
        have h1 := norm_sub_norm_le b (-(σ * (ζ / κ)))
        rw [sub_neg_eq_add, norm_neg, hn] at h1
        have h2 : 0 ≤ ε / √2 := by positivity
        intro h3
        linarith
      have h1 := IsParam.triangular.le_norm h h0
      rw [hnv] at h1
      have h2 := norm_add_le b (σ * (ζ / κ))
      rw [hn] at h2
      linarith
    have hsplit : z / κ = σ * (b + σ * (ζ / κ)) + (a / κ - σ * b) := by
      rw [hzz, add_div]
      linear_combination (-(ζ / κ)) * hσσ
    have hper : potential triangularLattice (z / κ) =
        potential triangularLattice (σ * (b + σ * (ζ / κ))) := by
      rw [hsplit]
      exact IsParam.triangular.potential_add hnot hlmem
    rw [hper]
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul (b + _)]
      exact potential_neg _ _ _
  exact ⟨ζ', hζ', hpot⟩

/-- The function `v` of Section 5 on the boundary of the pads, with any bound `M` for the error of
the expansion of `h` at the centre of a triangle. -/
theorem abs_hexagonal_function_sub_le (hε : 0 < ε) (hε' : ε < hexSide / 2) {a z : ℂ}
    (ha : a ∈ hexagonalVertices) (hz : ‖z - a‖ = ε) {M : ℝ}
    (hM : ∀ ζ : ℂ, ‖ζ‖ = ε / √2 → |potential triangularLattice (center 6 triSide + ζ) -
      potential triangularLattice (center 6 triSide) - ‖ζ‖ ^ 2 / 4| ≤ 1 / (2 * π) * M) :
    |potential triangularLattice ((√(3 / 2) : ℝ) * z) -
        potential triangularLattice (z / (√2 * exp (π / 6 * I))) -
        (1 / (2 * π) * Real.log (1 / (√(3 / 2) * ε)) + ε ^ 2 / 4 - triConst)| ≤
      1 / (2 * π) * (latticeConst 6 triangularLattice *
        ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) + M) := by
  set κ : ℂ := √2 * exp (π / 6 * I) with hκ
  set b : ℂ := center 6 triSide with hb
  set ζ : ℂ := z - a with hζ
  have hzz : z = a + ζ := by rw [hζ]; ring
  have hs : (0 : ℝ) < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
  -- the first term
  set w : ℂ := (√(3 / 2) : ℝ) * ζ with hw
  have hnw : ‖w‖ = √(3 / 2) * ε := by
    rw [hw, norm_mul, norm_real, Real.norm_of_nonneg hs.le, hz]
  have hwd : ‖w‖ < triSide / 2 := by
    rw [hnw, ← sqrt_mul_hexSide, mul_div_assoc]
    gcongr
  have hwpos : 0 < ‖w‖ := by rw [hnw]; positivity
  have hwΛ : w ∉ triangularLattice := by
    intro h
    have := IsParam.triangular.le_norm h (norm_pos_iff.1 hwpos)
    linarith [IsParam.triangular.pos]
  have e1 : potential triangularLattice ((√(3 / 2) : ℝ) * z) =
      potential triangularLattice w := by
    rw [hzz, mul_add, ← hw, add_comm]
    exact IsParam.triangular.potential_add hwΛ (mem_blackRed_iff.1 ha.1)
  have L3 := IsParam.triangular.abs_log_norm_sigma_sub_le (z := w)
    (IsParam.triangular.pow_le hwpos hwd)
  change |Real.log ‖sigma triangularLattice w‖ - Real.log ‖w‖| ≤
    latticeConst 6 triangularLattice * (‖w‖ ^ 6 + ‖w‖ ^ 12) at L3
  -- the second term
  obtain ⟨ζ', hζ', hpot⟩ := exists_potential_div_eq hε' ha hz
  rw [← hκ, ← hb] at hpot
  have E2 := hM ζ' hζ'
  have hpb : potential triangularLattice b = triConst := potential_center_triangular
  rw [hpb, hζ'] at E2
  rw [e1, hpot]
  have hlog : Real.log (1 / (√(3 / 2) * ε)) = -Real.log ‖w‖ := by rw [hnw, one_div, Real.log_inv]
  have hsq : (ε / √2) ^ 2 = ε ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hsq' : ‖w‖ ^ 2 = 3 / 2 * ε ^ 2 := by rw [hnw, mul_pow, Real.sq_sqrt (by norm_num)]
  have hpi : (0 : ℝ) < 1 / (2 * π) := by positivity
  have hval : potential triangularLattice w - potential triangularLattice (b + ζ') -
      (1 / (2 * π) * Real.log (1 / (√(3 / 2) * ε)) + ε ^ 2 / 4 - triConst) =
      -(1 / (2 * π) * (Real.log ‖sigma triangularLattice w‖ - Real.log ‖w‖)) -
        (potential triangularLattice (b + ζ') - triConst - (ε / √2) ^ 2 / 4) := by
    rw [hlog, hsq, potential, hsq']
    ring
  rw [hval]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_pos hpi, mul_add]
  rw [hnw] at L3
  rw [hnw]
  gcongr

/-- Formula (3.3) with any bound `M` for the error of the expansion of `h` at the centre of a
triangle. -/
theorem IsVoltage.abs_hexagonal_sub_le_of_forall (hu : IsVoltage hexagonalVertices ε u) (hε : 0 < ε)
    (hε' : ε < hexSide / 2) {M : ℝ}
    (hM : ∀ ζ : ℂ, ‖ζ‖ = ε / √2 → |potential triangularLattice (center 6 triSide + ζ) -
      potential triangularLattice (center 6 triSide) - ‖ζ‖ ^ 2 / 4| ≤ 1 / (2 * π) * M) :
    |-u 0 - (1 / (2 * π) * Real.log (1 / ε) - hexConst + ε ^ 2 / 4)| ≤
      1 / (2 * π) * (latticeConst 6 triangularLattice *
        ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) + M) := by
  obtain ⟨v, hv, hout, hv0, -, hb⟩ := exists_hexagonal_function
  set K : ℝ := 1 / (2 * π) * Real.log (1 / (√(3 / 2) * ε)) + ε ^ 2 / 4 - triConst with hK
  set E : ℝ := 1 / (2 * π) * (latticeConst 6 triangularLattice *
    ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) + M)
  have hne : hexagonalVertices.Nonempty := ⟨_, hexSide_mem_hexagonalVertices⟩
  have hnot : ∀ z ∈ closure (region hexagonalVertices ε), z ∉ hexagonalVertices := by
    intro z hz hmem
    have h0 := le_norm_sub_of_mem_closure hz z hmem
    rw [sub_self, norm_zero] at h0
    exact absurd h0 (not_le.2 hε)
  have hC2 : ∀ z ∈ closure (region hexagonalVertices ε),
      ContDiffAt ℝ 2 (fun x ↦ v x - K) z :=
    fun z hz ↦ (hv z (hnot z hz)).1.sub contDiffAt_const
  have hΔ : ∀ z ∈ region hexagonalVertices ε, Δ (fun x ↦ v x - K) z = 1 := by
    intro z hz
    have h := hv z (hnot z (subset_closure hz))
    rw [show (fun x ↦ v x - K) = v - fun _ ↦ K from rfl, h.1.laplacian_sub contDiffAt_const, h.2]
    simp [InnerProductSpace.laplacian_const]
  have hbdd : ∃ C : ℝ, ∀ z ∈ region hexagonalVertices ε, |v z - K| ≤ C := by
    obtain ⟨C, hC⟩ := hb ε hε
    refine ⟨C + |K|, fun z hz ↦ (abs_sub _ _).trans ?_⟩
    gcongr
    exact hC z (le_norm_sub_of_mem_closure (subset_closure hz))
  have hfr : ∀ z ∈ frontier (region hexagonalVertices ε), |v z - K| ≤ E := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := locFinite_hexagonalVertices.exists_norm_sub_eq hz
    have hzBR : z ∉ lattice hexSide (exp (π / 3 * I)) := by
      intro hmem
      have hsub : z - a ∈ lattice hexSide (exp (π / 3 * I)) := by
        rw [sub_eq_add_neg]
        exact add_mem_lattice hmem (neg_mem_lattice_iff.2 ha.1)
      have h := hexSide_le_norm_of_mem hsub (norm_pos_iff.1 (hza ▸ hε))
      linarith [hexSide_pos]
    rw [hout z hzBR]
    exact abs_hexagonal_function_sub_le hε hε' ha hza hM
  have h0 : (0 : ℂ) ∈ region hexagonalVertices ε := by
    refine mem_region_iff.2 fun a ha ↦ ?_
    have h := hexSide_le_norm ha zero_mem_redLattice
    rw [sub_zero] at h
    rw [zero_sub, norm_neg]
    linarith [hexSide_pos]
  have key := hu.abs_sub_le locFinite_hexagonalVertices hne hε (v := fun x ↦ v x - K)
    (fun z hz ↦ (hC2 z (subset_closure hz)).contDiffWithinAt) hΔ
    (fun z hz ↦ (hC2 z hz).continuousAt.continuousWithinAt) hbdd hfr 0 (subset_closure h0)
  have hval : 1 / (2 * π) * Real.log (1 / ε) - hexConst + ε ^ 2 / 4 = -(v 0 - K) := by
    have hs : (0 : ℝ) < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
    have hlog : Real.log (1 / (√(3 / 2) * ε)) =
        Real.log (1 / ε) - (Real.log 3 - Real.log 2) / 2 := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hs.ne' hε.ne',
        Real.log_sqrt (by norm_num), Real.log_div (by norm_num) (by norm_num)]
      ring
    rw [hv0, hK, hlog, hexConst_eq]
    ring
  rw [hval, neg_sub_neg, abs_sub_comm]
  exact key

/-- **Formula (3.3)** with an explicit error term: the voltage drop at the centre of a hexagon. -/
theorem IsVoltage.abs_hexagonal_sub_le (hu : IsVoltage hexagonalVertices ε u) (hε : 0 < ε)
    (hε' : ε < hexSide / 2) :
    |-u 0 - (1 / (2 * π) * Real.log (1 / ε) - hexConst + ε ^ 2 / 4)| ≤
      1 / (2 * π) * (latticeConst 6 triangularLattice *
        ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) + 9 / 8 * hexCubicConst * ε ^ 3) := by
  refine hu.abs_hexagonal_sub_le_of_forall hε hε' fun ζ hζ ↦ ?_
  have hsmall : ‖ζ‖ ≤ ‖center 6 triSide‖ / 2 := by
    rw [hζ, norm_center_eq, div_right_comm]
    gcongr
  refine (abs_potential_center_add_sub_le hsmall).trans_eq ?_
  rw [hζ, hexCubicConst_eq]
  ring

/-- A sharper form of (3.3), which is used in the comparison of the arrangements for all the sizes
of the pads. Here `w = ε³ / d₃³`. -/
theorem IsVoltage.abs_hexagonal_sub_le_sharp (hu : IsVoltage hexagonalVertices ε u) (hε : 0 < ε)
    (hε' : ε < hexSide / 2) {w : ℝ} (hw : w = ε ^ 3 / hexSide ^ 3) :
    |-u 0 - (1 / (2 * π) * Real.log (1 / ε) - hexConst + ε ^ 2 / 4)| ≤
      1 / (2 * π) * (latticeConst 6 triangularLattice *
        ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) +
        ((7 / 8 * w + 1 / 8 * w ^ 2) * (1 + (7 / 8 * w + 1 / 8 * w ^ 2)) +
          9 / 8 * (hexCubicConst * ε ^ 3 - 9 / 8 * w))) := by
  refine hu.abs_hexagonal_sub_le_of_forall hε hε' fun ζ hζ ↦ ?_
  have hsmall : ‖ζ‖ ≤ ‖center 6 triSide‖ / 2 := by
    rw [hζ, norm_center_eq, div_right_comm]
    gcongr
  have hd := hexSide_pos
  have hw' : w = ‖ζ‖ ^ 3 / ‖center 6 triSide‖ ^ 3 := by
    rw [hw, hζ, norm_center_eq]
    field_simp
  have hS : ‖ζ‖ ^ 3 * (1 / 3 * ∑' l : triangularLattice,
      1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) = hexCubicConst * ε ^ 3 := by
    rw [hζ, hexCubicConst_eq]
    ring
  rw [← hS]
  exact abs_potential_center_add_sub_le_sharp hsmall hw' 

/-- The constant of (3.3) as in Section 5: `|A|² / 8 - (2π)⁻¹ log |σ_R(A)|` with `A = d₃`. -/
theorem hexConst_eq_sigma :
    hexConst = hexSide ^ 2 / 8 - 1 / (2 * π) * Real.log ‖sigma redLattice hexSide‖ := by
  have hd : (triSide : ℂ) ≠ 0 := ofReal_ne_zero.2 IsParam.triangular.pos.ne'
  have hα := IsParam.triangular.im_pos
  set κ : ℂ := √2 * exp (π / 6 * I) with hκ
  have hnorm : ‖κ‖ = √2 := norm_kappa
  have hR : redLattice = lattice (κ * triSide) (exp (π / 3 * I)) := by
    ext z
    rw [mem_redLattice_iff, ← hκ, triangularLattice, ← mul_mem_lattice_mul_iff kappa_ne,
      ← hκ, mul_div_cancel₀ z (show κ ≠ 0 from kappa_ne)]
  have hA : (hexSide : ℂ) = κ * (triSide - center 6 triSide) := hexSide_eq_kappa_mul
  have hn : ‖(triSide : ℂ) - center 6 triSide‖ = ‖center 6 triSide‖ := by
    have h := congrArg norm hA
    rw [norm_real, Real.norm_of_nonneg hexSide_pos.le, norm_mul, hnorm] at h
    rw [norm_center_eq, h, mul_div_cancel_left₀ _ (by positivity : (√2 : ℝ) ≠ 0)]
  have hσ : ‖sigma triangularLattice (triSide - center 6 triSide)‖ =
      ‖sigma triangularLattice (center 6 triSide)‖ := by
    have hT : (triSide : ℂ) ∈ triangularLattice := ⟨1, 0, by simp⟩
    have h := IsParam.triangular.norm_sigma_add (-center 6 triSide) hT
    rw [neg_add_eq_sub, norm_neg, hn, sub_self, mul_zero, Real.exp_zero, one_mul] at h
    change ‖sigma triangularLattice _‖ = ‖sigma triangularLattice _‖ at h
    rw [h, triangularLattice, sigma_neg, norm_neg]
  have hσ0 : ‖sigma triangularLattice (center 6 triSide)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, Ne, triangularLattice, sigma_eq_zero_iff hd hα]
    exact IsParam.triangular.center_notMem
  have hval : ‖sigma redLattice hexSide‖ =
      √2 * ‖sigma triangularLattice (center 6 triSide)‖ := by
    rw [hR, hA, sigma_mul_lattice (show κ ≠ 0 from kappa_ne), norm_mul, hnorm, ← hσ,
      triangularLattice]
  have hsq : hexSide ^ 2 / 8 = ‖center 6 triSide‖ ^ 2 / 4 := by
    rw [norm_center_eq, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [hval, hsq, hexConst_eq, ← potential_center_triangular, potential,
    Real.log_mul (by positivity) hσ0, Real.log_sqrt (by norm_num)]
  ring

end VoltageDrop
