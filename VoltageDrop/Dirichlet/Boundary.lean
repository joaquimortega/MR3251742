/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Maximum
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Regularity up to the boundary of the pads

The solution extends smoothly across the boundary of an isolated pad (Schwarz reflection), so its
gradient has a limit there, which is normal to the circle and points to the centre of the pad. See
`blueprint/C_dirichlet.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {P : Set ℂ} {ε : ℝ} {u : ℂ → ℝ}

/-- A harmonic function composed with an analytic function is harmonic. -/
private theorem harmonicAt_comp_analyticAt {f : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hf : InnerProductSpace.HarmonicAt f (g z)) (hg : AnalyticAt ℂ g z) :
    InnerProductSpace.HarmonicAt (fun w ↦ f (g w)) z := by
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually
  obtain ⟨F, hF, hFf⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := f) (z := g z) (R := R) hb
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2
    ((hF _ (mem_ball_self hR)).comp hg).harmonicAt_re
  filter_upwards [hg.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))] with w hw
  exact (hFf hw).symm

/-- A continuous function which is odd with respect to `ζ ↦ -conj ζ` and harmonic off the
imaginary axis is harmonic. -/
private theorem harmonicOnNhd_of_odd {W : ℂ → ℝ} {r : ℝ} (hc : ContinuousOn W (ball 0 r))
    (hodd : ∀ ζ ∈ ball (0 : ℂ) r, W (-conj ζ) = -W ζ)
    (hh : ∀ ζ ∈ ball (0 : ℂ) r, ζ.re ≠ 0 → InnerProductSpace.HarmonicAt W ζ) :
    InnerProductSpace.HarmonicOnNhd W (ball 0 r) := by
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := MeasureTheory.volume) isOpen_ball hc
    fun x hx ↦ Eventually.frequently ?_
  by_cases hx0 : x.re = 0
  · set l : ℂ ≃ₗᵢ[ℝ] ℂ := conjLIE.trans (LinearIsometryEquiv.neg ℝ)
    have hlx : l x = x := by
      apply Complex.ext <;> simp [l, hx0]
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    have hρsub : ball x ρ ⊆ ball 0 r := (ball_subset_ball hρ.2.le).trans hsub
    have hpre : l ⁻¹' ball x ρ = ball x ρ := by
      conv_lhs => rw [← hlx]
      exact l.toIsometryEquiv.preimage_ball (l x) ρ |>.trans (by simp)
    have h1 : ∫ y in ball x ρ, W (l y) = ∫ y in ball x ρ, W y := by
      have := l.measurePreserving.setIntegral_preimage_emb
        l.toHomeomorph.measurableEmbedding W (ball x ρ)
      rwa [hpre] at this
    have h2 : ∫ y in ball x ρ, W (l y) = -∫ y in ball x ρ, W y := by
      rw [← MeasureTheory.integral_neg]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_ball fun y hy ↦
        hodd y (hρsub hy)
    have h3 : W x = 0 := by
      have h4 : -conj x = x := hlx
      have h5 := hodd x hx
      rw [h4] at h5
      linarith
    rw [MeasureTheory.setAverage_eq, h3, show ∫ y in ball x ρ, W y = 0 by linarith, smul_zero]
  · have h := (hh x hx hx0).eventually
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 h
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    exact InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq
      (fun y hy ↦ hsub y (closedBall_subset_ball hρ.2 hy)) hρ.1

/-- The Laplacian of `|z - a|²` is `4`. -/
private theorem laplacian_norm_sub_sq (a z : ℂ) : Δ (fun w : ℂ ↦ ‖w - a‖ ^ 2) z = 4 := by
  have h1 : fderiv ℝ (fun w : ℂ ↦ ‖w - a‖ ^ 2) = fun w ↦ (2 : ℝ) • innerSL ℝ (w - a) := by
    ext1 w
    have := ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const a).norm_sq
    rw [show (fun w : ℂ ↦ ‖w - a‖ ^ 2) = fun x ↦ ‖id x - a‖ ^ 2 from rfl, this.fderiv,
      two_smul, two_smul]
    rfl
  have h2 : HasFDerivAt (fun w : ℂ ↦ (2 : ℝ) • innerSL ℝ (w - a))
      ((2 : ℝ) • (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) z := by
    have h3 := (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a)
    exact h3.const_smul (2 : ℝ)
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_two_apply, h1, h2.fderiv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_apply]
  change 2 * ⟪(1 : ℂ), 1⟫_ℝ + 2 * ⟪I, I⟫_ℝ = 4
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_one, Complex.norm_I]
  norm_num

/-- **Schwarz reflection** in a circle for a harmonic function which vanishes on the circle. -/
theorem exists_harmonicAt_eventuallyEq {a z₀ : ℂ} (hε : 0 < ε) (hz₀ : ‖z₀ - a‖ = ε) {w : ℂ → ℝ}
    {U : Set ℂ} (hU : U ∈ 𝓝 z₀)
    (hw : ∀ z ∈ U, ε < ‖z - a‖ → InnerProductSpace.HarmonicAt w z)
    (hc : ContinuousOn w (U ∩ {z | ε ≤ ‖z - a‖})) (h0 : ∀ z ∈ U, ‖z - a‖ = ε → w z = 0) :
    ∃ W : ℂ → ℝ, InnerProductSpace.HarmonicAt W z₀ ∧
      ∀ᶠ z in 𝓝 z₀, ε ≤ ‖z - a‖ → W z = w z := by
  set φ : ℂ → ℂ := fun ζ ↦ a + (z₀ - a) * exp ζ
  set σ : ℂ → ℂ := fun ζ ↦ -conj ζ
  have hφn : ∀ ζ, ‖φ ζ - a‖ = ε * Real.exp ζ.re := fun ζ ↦ by
    simp [φ, hz₀, Complex.norm_exp]
  have hφc : Continuous φ := by fun_prop
  have hφa : ∀ ζ, AnalyticAt ℂ φ ζ := fun ζ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_cexp)
  have hφ0 : φ 0 = z₀ := by simp [φ]
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (hφc.continuousAt.preimage_mem_nhds (x := 0) (hφ0.symm ▸ hU))
  have hσr : ∀ ζ ∈ ball (0 : ℂ) r, σ ζ ∈ ball (0 : ℂ) r := fun ζ hζ ↦ by
    simpa [σ] using hζ
  have hge : ∀ ζ : ℂ, 0 ≤ ζ.re → ε ≤ ‖φ ζ - a‖ := fun ζ hζ ↦ by
    rw [hφn]; exact le_mul_of_one_le_right hε.le (Real.one_le_exp hζ)
  have hgt : ∀ ζ : ℂ, 0 < ζ.re → ε < ‖φ ζ - a‖ := fun ζ hζ ↦ by
    rw [hφn]; exact lt_mul_of_one_lt_right hε (Real.one_lt_exp_iff.2 hζ)
  have haxis : ∀ ζ ∈ ball (0 : ℂ) r, ζ.re = 0 → w (φ ζ) = 0 := fun ζ hζ h ↦
    h0 _ (hrU hζ) (by rw [hφn, h, Real.exp_zero, mul_one])
  have hσ0 : ∀ ζ : ℂ, ζ.re = 0 → σ ζ = ζ := fun ζ h ↦ by
    apply Complex.ext <;> simp [σ, h]
  set W₀ : ℂ → ℝ := fun ζ ↦ if 0 ≤ ζ.re then w (φ ζ) else -w (φ (σ ζ)) with hW₀
  have hW₀c : ContinuousOn W₀ (ball 0 r) := by
    refine ContinuousOn.if (fun ζ hζ ↦ ?_) ?_ ?_
    · rw [Complex.frontier_setOfPred_le_re] at hζ
      have h : ζ.re = 0 := hζ.2
      rw [hσ0 ζ h, haxis ζ hζ.1 h, neg_zero]
    · rw [(isClosed_le continuous_const Complex.continuous_re).closure_eq]
      exact hc.comp hφc.continuousOn fun ζ hζ ↦ ⟨hrU hζ.1, hge ζ hζ.2⟩
    · simp only [not_le]
      rw [Complex.closure_setOfPred_re_lt]
      refine (hc.comp (f := fun ζ ↦ φ (σ ζ)) (by fun_prop) fun ζ hζ ↦ ?_).neg
      refine ⟨hrU (hσr ζ hζ.1), hge _ ?_⟩
      have h : ζ.re ≤ 0 := hζ.2
      simpa [σ] using h
  have hodd : ∀ ζ ∈ ball (0 : ℂ) r, W₀ (σ ζ) = -W₀ ζ := by
    intro ζ hζ
    have hre : (σ ζ).re = -ζ.re := by simp [σ]
    have hσσ : σ (σ ζ) = ζ := by simp [σ]
    rcases lt_trichotomy ζ.re 0 with h | h | h
    · simp only [hW₀, hre, hσσ, ite_eq_left (neg_nonneg.2 h.le), ite_eq_right h.not_ge, neg_neg]
    · rw [hσ0 ζ h]
      simp only [hW₀, ite_eq_left h.ge, haxis ζ hζ h, neg_zero]
    · have h' : ¬0 ≤ -ζ.re := by linarith
      simp only [hW₀, hre, hσσ, ite_eq_right h', ite_eq_left h.le]
  have hhp : ∀ ζ ∈ ball (0 : ℂ) r, 0 < ζ.re →
      InnerProductSpace.HarmonicAt (fun η ↦ w (φ η)) ζ := fun ζ hζ h ↦
    harmonicAt_comp_analyticAt (hw _ (hrU hζ) (hgt ζ h)) (hφa ζ)
  have hW₀h : InnerProductSpace.HarmonicOnNhd W₀ (ball 0 r) := by
    refine harmonicOnNhd_of_odd hW₀c hodd fun ζ hζ h ↦ ?_
    rcases lt_or_gt_of_ne h with h | h
    · set l : ℂ ≃ₗᵢ[ℝ] ℂ := conjLIE.trans (LinearIsometryEquiv.neg ℝ)
      have h1 : InnerProductSpace.HarmonicAt ((fun η ↦ w (φ η)) ∘ l) ζ :=
        (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff l).2
          (hhp (σ ζ) (hσr ζ hζ) (by simpa [σ] using h))
      refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h1.neg
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h]
        with η (hη : η.re < 0)
      simp only [hW₀, ite_eq_right hη.not_ge]
      rfl
    · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hhp ζ hζ h)
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h]
        with η (hη : 0 < η.re)
      simp only [hW₀, ite_eq_left hη.le]
  have hza : z₀ - a ≠ 0 := norm_pos_iff.1 (hz₀.symm ▸ hε)
  set g : ℂ → ℂ := fun z ↦ log ((z - a) / (z₀ - a))
  have hg1 : (z₀ - a) / (z₀ - a) = 1 := div_self hza
  have hg0 : g z₀ = 0 := by simp [g]
  have hga : AnalyticAt ℂ g z₀ :=
    ((analyticAt_id.sub analyticAt_const).div_const).clog (by simp [hg1])
  refine ⟨fun z ↦ W₀ (g z), harmonicAt_comp_analyticAt
    (hg0.symm ▸ hW₀h 0 (mem_ball_self hr)) hga, ?_⟩
  filter_upwards [isOpen_ne.mem_nhds (sub_ne_zero.1 hza : z₀ ≠ a)] with z hza' hz
  have hq : (z - a) / (z₀ - a) ≠ 0 := div_ne_zero (sub_ne_zero.2 hza') hza
  have hφg : φ (g z) = z := by
    simp only [φ, g, exp_log hq]
    rw [mul_div_cancel₀ _ hza, add_sub_cancel]
  have hre : 0 ≤ (g z).re := by
    simp only [g, log_re, norm_div, hz₀]
    exact Real.log_nonneg ((one_le_div hε).2 hz)
  simp only [hW₀, ite_eq_left hre, hφg]

/-- The Laplacian of `(|z - a|² - ε²) / 4` is `1`. -/
private theorem laplacian_quadratic (a : ℂ) (ε : ℝ) (z : ℂ) :
    Δ (fun w : ℂ ↦ ((‖w - a‖ ^ 2 - ε ^ 2) / 4 : ℝ)) z = 1 := by
  have h1 : (fun w : ℂ ↦ ((‖w - a‖ ^ 2 - ε ^ 2) / 4 : ℝ)) =
      (4 : ℝ)⁻¹ • ((fun w : ℂ ↦ ‖w - a‖ ^ 2) - fun _ ↦ ε ^ 2) := by
    ext w
    simp [div_eq_inv_mul]
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w - a‖ ^ 2) z :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  have h3 : ContDiffAt ℝ 2 (fun _ : ℂ ↦ ε ^ 2) z := contDiffAt_const
  have h4 : ContDiffAt ℝ 2 ((fun w : ℂ ↦ ‖w - a‖ ^ 2) - fun _ ↦ ε ^ 2) z := h2.sub h3
  rw [h1, InnerProductSpace.laplacian_smul _ h4, h2.laplacian_sub h3,
    laplacian_norm_sub_sq, InnerProductSpace.laplacian_const]
  norm_num

/-- A real linear form on the plane which vanishes on the tangent of a circle is a multiple of the
scalar product with the radius. -/
private theorem apply_eq_of_apply_mul_I {x : ℂ} (hε : 0 < ε) (hx : ‖x‖ = ε) (L : ℂ →L[ℝ] ℝ)
    (hL : L (x * I) = 0) (e : ℂ) : L e = L x / ε ^ 2 * ⟪x, e⟫_ℝ := by
  have hdec : e = (⟪x, e⟫_ℝ / ε ^ 2) • x + (⟪x * I, e⟫_ℝ / ε ^ 2) • (x * I) := by
    have hn : x.re ^ 2 + x.im ^ 2 = ε ^ 2 := by
      rw [← hx, Complex.sq_norm, Complex.normSq_apply]; ring
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    apply Complex.ext <;>
    · simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.inner,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, ← hn]
      have : x.re ^ 2 + x.im ^ 2 ≠ 0 := hn ▸ hε2
      field_simp
      ring
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, map_smul, hL, smul_zero, add_zero, smul_eq_mul]
  ring

/-- The solution agrees, near a boundary point of an isolated pad and outside the pad, with a
function which is `C²` at that point. -/
private theorem IsVoltage.exists_contDiffAt_eventuallyEq (hu : IsVoltage P ε u) (hP : LocFinite P)
    (hε : 0 < ε) {a z₀ : ℂ} (ha : a ∈ P) (hsep : ∀ b ∈ P, a ≠ b → 2 * ε < ‖a - b‖)
    (hz₀ : ‖z₀ - a‖ = ε) :
    ∃ v : ℂ → ℝ, ContDiffAt ℝ 2 v z₀ ∧ (∀ᶠ z in 𝓝 z₀, ε ≤ ‖z - a‖ → v z = u z) ∧
      (∀ᶠ z in 𝓝 z₀, ‖z - a‖ = ε → u z = 0) ∧ u z₀ = 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, a + (1 + t : ℝ) * (z₀ - a) ∈ region P ε := by
  have hΩ := hP.isOpen_region ε
  set U := region (P \ {a}) ε with hUdef
  have hP' : LocFinite (P \ {a}) := fun R ↦
    (hP R).subset (inter_subset_inter_left _ sdiff_subset)
  have hUo : IsOpen U := hP'.isOpen_region ε
  have hUΩ : ∀ z ∈ U, ε < ‖z - a‖ → z ∈ region P ε := by
    intro z hz hza
    rw [mem_region_iff]
    intro b hb
    by_cases hba : b = a
    · rwa [hba]
    · exact mem_region_iff.1 hz b ⟨hb, hba⟩
  have hz₀U : z₀ ∈ U := by
    rw [hUdef, mem_region_iff]
    rintro b ⟨hb, hba⟩
    have h1 := hsep b hb (Ne.symm hba)
    have h2 : ‖a - b‖ ≤ ‖z₀ - a‖ + ‖z₀ - b‖ := by
      rw [norm_sub_rev z₀ a]; exact norm_sub_le_norm_sub_add_norm_sub a z₀ b
    linarith
  set γ : ℂ → ℝ → ℂ := fun z t ↦ a + (1 + t : ℝ) * (z - a)
  have hγt : ∀ z, Tendsto (γ z) (𝓝[>] 0) (𝓝 z) := by
    intro z
    have : Continuous (γ z) := by fun_prop
    have h0 : γ z 0 = z := by simp [γ]
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at h
  have hγΩ : ∀ z ∈ U, ‖z - a‖ = ε → ∀ᶠ t in 𝓝[>] 0, γ z t ∈ region P ε := by
    intro z hz hza
    filter_upwards [(hγt z).eventually (hUo.mem_nhds hz), self_mem_nhdsWithin]
      with t ht (htpos : 0 < t)
    refine hUΩ _ ht ?_
    have : γ z t - a = (1 + t : ℝ) * (z - a) := by simp [γ]
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hza]
    nlinarith
  have hcl : ∀ z ∈ U, ε ≤ ‖z - a‖ → z ∈ closure (region P ε) := by
    intro z hz hza
    rcases hza.lt_or_eq with h | h
    · exact subset_closure (hUΩ z hz h)
    · exact mem_closure_of_tendsto (hγt z) (hγΩ z hz h.symm)
  have hfr : ∀ z ∈ U, ‖z - a‖ = ε → u z = 0 := by
    intro z hz hza
    refine hu.eq_zero z ?_
    rw [hΩ.frontier_eq]
    refine ⟨hcl z hz hza.ge, fun h ↦ ?_⟩
    exact (mem_region_iff.1 h a ha).ne' hza
  set p : ℂ → ℝ := fun z ↦ (‖z - a‖ ^ 2 - ε ^ 2) / 4
  have hpc : ContDiff ℝ 2 p :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const 4
  have hpΔ : ∀ z, Δ p z = 1 := laplacian_quadratic a ε
  have hwh : ∀ z ∈ U, ε < ‖z - a‖ → InnerProductSpace.HarmonicAt (fun z ↦ u z - p z) z := by
    intro z hz hza
    have hzΩ := hUΩ z hz hza
    have hcd : ∀ y ∈ region P ε, ContDiffAt ℝ 2 u y := fun y hy ↦
      hu.contDiffOn.contDiffAt (hΩ.mem_nhds hy)
    refine ⟨(hcd z hzΩ).sub hpc.contDiffAt, ?_⟩
    filter_upwards [hΩ.mem_nhds hzΩ] with y hy
    have h : Δ (u - p) y = Δ u y - Δ p y := (hcd y hy).laplacian_sub hpc.contDiffAt
    change Δ (u - p) y = 0
    rw [h, hu.laplacian_eq y hy, hpΔ, sub_self]
  have hwc : ContinuousOn (fun z ↦ u z - p z) (U ∩ {z | ε ≤ ‖z - a‖}) :=
    (hu.continuousOn.mono (show U ∩ {z | ε ≤ ‖z - a‖} ⊆ closure (region P ε) from
      fun z hz ↦ hcl z hz.1 hz.2)).sub hpc.continuous.continuousOn
  have hp0 : ∀ z : ℂ, ‖z - a‖ = ε → p z = 0 := fun z hz ↦ by simp [p, hz]
  obtain ⟨W, hW, hWw⟩ := exists_harmonicAt_eventuallyEq hε hz₀ (hUo.mem_nhds hz₀U) hwh hwc
    fun z hz hza ↦ by rw [hfr z hz hza, hp0 z hza, sub_zero]
  refine ⟨fun z ↦ W z + p z, hW.1.add hpc.contDiffAt,
    hWw.mono fun z h hz ↦ by simp only [h hz, sub_add_cancel],
    eventually_of_mem (hUo.mem_nhds hz₀U) hfr, hfr z₀ hz₀U hz₀, hγΩ z₀ hz₀U hz₀⟩

/-- The gradient of the solution has a limit at the boundary points of an isolated pad with centre
`a`; it is a negative multiple of `z₀ - a`, or zero. -/
theorem IsVoltage.exists_tendsto_fderiv (hu : IsVoltage P ε u) (hP : LocFinite P) (hε : 0 < ε)
    {a z₀ : ℂ} (ha : a ∈ P) (hsep : ∀ b ∈ P, a ≠ b → 2 * ε < ‖a - b‖) (hz₀ : ‖z₀ - a‖ = ε) :
    ∃ g ≤ (0 : ℝ), ∀ v : ℂ,
      Tendsto (fun z ↦ fderiv ℝ u z v) (𝓝[region P ε] z₀) (𝓝 (g * ⟪z₀ - a, v⟫_ℝ)) := by
  have hΩ := hP.isOpen_region ε
  obtain ⟨v, hvc, hvu, hu0, huz₀, hγΩ⟩ :=
    hu.exists_contDiffAt_eventuallyEq hP hε ha hsep hz₀
  have hvd : HasFDerivAt v (fderiv ℝ v z₀) z₀ :=
    (hvc.differentiableAt (by norm_num)).hasFDerivAt
  have hvz₀ : v z₀ = 0 := by rw [hvu.self_of_nhds hz₀.ge, huz₀]
  have hlim : ∀ e, Tendsto (fun z ↦ fderiv ℝ u z e) (𝓝[region P ε] z₀)
      (𝓝 (fderiv ℝ v z₀ e)) := by
    intro e
    have h1 : ContinuousAt (fun z ↦ fderiv ℝ v z e) z₀ :=
      (hvc.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hvu.eventually_nhds, self_mem_nhdsWithin] with z h hz
    have h2 : v =ᶠ[𝓝 z] u := by
      filter_upwards [h, hΩ.mem_nhds hz] with y hy hyΩ
      exact hy (mem_region_iff.1 hyΩ a ha).le
    rw [h2.fderiv_eq]
  set x := z₀ - a
  have htan : fderiv ℝ v z₀ (x * I) = 0 := by
    set c : ℝ → ℂ := fun t ↦ a + x * exp (t * I)
    have hc0 : c 0 = z₀ := by simp [c, x]
    have hcd : HasDerivAt c (x * I) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
      exact ((h1.cexp.const_mul x).const_add a).congr_deriv (by simp)
    have h2 : HasDerivAt (v ∘ c) (fderiv ℝ v z₀ (x * I)) 0 :=
      (show HasFDerivAt v (fderiv ℝ v z₀) (c 0) by rw [hc0]; exact hvd).comp_hasDerivAt 0 hcd
    have h3 : v ∘ c =ᶠ[𝓝 0] fun _ ↦ 0 := by
      have hct : Tendsto c (𝓝 0) (𝓝 z₀) := hc0 ▸ hcd.continuousAt.tendsto
      filter_upwards [hct.eventually hvu, hct.eventually hu0] with t h1 h4
      have h5 : ‖c t - a‖ = ε := by simp [c, hz₀, Complex.norm_exp]
      rw [Function.comp_apply, h1 h5.ge, h4 h5]
    exact h2.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq h3)
  set γ : ℝ → ℂ := fun t ↦ a + (1 + t : ℝ) * x
  have hrad : fderiv ℝ v z₀ x ≤ 0 := by
    have hcd : HasDerivAt γ x 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp
      exact ((h1.mul_const x).const_add a).congr_deriv (one_mul x)
    have hc0 : γ 0 = z₀ := by simp [γ, x]
    have h2 : HasDerivAt (v ∘ γ) (fderiv ℝ v z₀ x) 0 :=
      (show HasFDerivAt v (fderiv ℝ v z₀) (γ 0) by rw [hc0]; exact hvd).comp_hasDerivAt 0 hcd
    refine le_of_tendsto h2.tendsto_slope_zero_right ?_
    have hγt : Tendsto γ (𝓝[>] 0) (𝓝 z₀) :=
      (hc0 ▸ hcd.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    filter_upwards [hγΩ, hγt.eventually hvu, self_mem_nhdsWithin]
      with t h1 h3 (ht : 0 < t)
    have h4 := hu.nonpos hP ⟨a, ha⟩ hε _ (subset_closure h1)
    rw [zero_add, Function.comp_apply, Function.comp_apply, hc0, hvz₀, sub_zero,
      h3 (mem_region_iff.1 h1 a ha).le, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le) h4
  refine ⟨fderiv ℝ v z₀ x / ε ^ 2, div_nonpos_of_nonpos_of_nonneg hrad (sq_nonneg ε), fun e ↦ ?_⟩
  rw [← apply_eq_of_apply_mul_I hε hz₀ (fderiv ℝ v z₀) htan e]
  exact hlim e

end VoltageDrop
