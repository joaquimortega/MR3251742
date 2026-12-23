/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Region
public import TauCeti.Analysis.PDE.Perron.Barrier

/-!
# The maximum principle between the pads, uniqueness and symmetry

The domain is unbounded. For bounded functions the maximum principle holds, because
`log (|z - a| / ε)`, with `a` the centre of a pad, is positive and harmonic in the domain and tends
to infinity. See `blueprint/C_dirichlet.md`.

## Implementation notes

NOTEBOOK: the paper speaks of "the solution of (2.1)" and applies "the maximum principle" in
`Ω_ε`, which is unbounded; without a condition at infinity the solution is not unique. Here the
solution is the bounded one.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {P : Set ℂ} {ε M : ℝ} {u v f : ℂ → ℝ}

/-- A multiple of the barrier `log ‖z - a‖ - log ε` of a pad is harmonic away from its centre. -/
theorem harmonicAt_mul_log_norm_sub_sub_log {a x : ℂ} (hx : x ≠ a) (c ε : ℝ) :
    InnerProductSpace.HarmonicAt (fun z ↦ c * (Real.log ‖z - a‖ - Real.log ε)) x := by
  have h : InnerProductSpace.HarmonicAt (fun z ↦ Real.log ‖z - a‖) x :=
    (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.2 hx)
  exact (h.sub (InnerProductSpace.harmonicAt_const (Real.log ε))).const_smul (c := c)

/-- **Maximum principle** for functions bounded above. -/
theorem LocFinite.le_of_laplacian_nonneg (hP : LocFinite P) (hne : P.Nonempty) (hε : 0 < ε)
    (hf : ContDiffOn ℝ 2 f (region P ε)) (hΔ : ∀ z ∈ region P ε, 0 ≤ Δ f z)
    (hc : ContinuousOn f (closure (region P ε))) (hb : BddAbove (f '' region P ε))
    (hM : ∀ z ∈ frontier (region P ε), f z ≤ M) : ∀ z ∈ closure (region P ε), f z ≤ M := by
  have hΩ := hP.isOpen_region ε
  suffices H : ∀ z ∈ region P ε, f z ≤ M from
    fun z hz ↦ le_on_closure H hc continuousOn_const hz
  obtain ⟨a, ha⟩ := hne
  obtain ⟨B, hB⟩ := hb
  have hBc : ∀ x ∈ closure (region P ε), f x ≤ B := fun x hx ↦
    le_on_closure (fun y hy ↦ hB (mem_image_of_mem f hy)) hc continuousOn_const hx
  intro z₀ hz₀
  set ℓ : ℂ → ℝ := fun z ↦ Real.log ‖z - a‖ - Real.log ε with hℓ
  have hδ : ∀ δ > 0, f z₀ ≤ M + δ * ℓ z₀ := by
    intro δ hδ
    set R := max (‖z₀ - a‖ + 1) (ε * Real.exp ((B - M) / δ))
    set U := region P ε ∩ ball a R
    have hUo : IsOpen U := hΩ.inter isOpen_ball
    have hUΩ : closure U ⊆ closure (region P ε) := closure_mono inter_subset_left
    have hharm : ∀ x ∈ closure (region P ε),
        InnerProductSpace.HarmonicAt (fun z ↦ M + δ * ℓ z) x := fun x hx ↦
      (InnerProductSpace.harmonicAt_const M).add <| harmonicAt_mul_log_norm_sub_sub_log
        (sub_ne_zero.1 (norm_pos_iff.1 (hε.trans_le (le_norm_sub_of_mem_closure hx a ha)))) δ ε
    have hsub : TauCeti.SubharmonicOn f U :=
      (hf.mono inter_subset_left).subharmonicOn_of_laplacian_nonneg hUo
        fun x hx ↦ hΔ x hx.1
    have hle : ∀ x ∈ frontier U, f x ≤ M + δ * ℓ x := by
      intro x hx
      have hxc : x ∈ closure (region P ε) := hUΩ (frontier_subset_closure hx)
      rcases frontier_inter_subset _ _ hx with ⟨h1, -⟩ | ⟨-, h2⟩
      · have h3 : 0 ≤ ℓ x := sub_nonneg.2
          (Real.log_le_log hε (le_norm_sub_of_mem_closure hxc a ha))
        have h4 := mul_nonneg hδ.le h3
        linarith [hM x h1]
      · have h3 : ‖x - a‖ = R := by
          rw [← dist_eq_norm]; exact frontier_ball_subset_sphere h2
        have h4 : (B - M) / δ ≤ ℓ x := by
          have h5 : Real.log (ε * Real.exp ((B - M) / δ)) ≤ Real.log R :=
            Real.log_le_log (by positivity) (le_max_right _ _)
          rw [Real.log_mul hε.ne' (Real.exp_ne_zero _), Real.log_exp] at h5
          simp only [hℓ, h3]
          linarith
        rw [div_le_iff₀ hδ] at h4
        linarith [hBc x hxc]
    refine hsub.le_of_le_frontier hUo (isBounded_ball.subset inter_subset_right)
      (hc.mono hUΩ) (fun x hx ↦ hharm x (subset_closure hx.1))
      (fun x hx ↦ (hharm x (hUΩ hx)).1.continuousAt.continuousWithinAt) hle z₀
      (subset_closure ⟨hz₀, ?_⟩)
    rw [mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hlim : Tendsto (fun δ ↦ M + δ * ℓ z₀) (𝓝[>] 0) (𝓝 M) := by
    have : Continuous fun δ ↦ M + δ * ℓ z₀ := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hδ)

/-- The voltage between the pads is not positive. -/
theorem IsVoltage.nonpos (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty)
    (hε : 0 < ε) : ∀ z ∈ closure (region P ε), u z ≤ 0 := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine hP.le_of_laplacian_nonneg hne hε hu.contDiffOn
    (fun z hz ↦ by rw [hu.laplacian_eq z hz]; exact zero_le_one) hu.continuousOn ⟨C, ?_⟩
    (fun z hz ↦ (hu.eq_zero z hz).le)
  rintro _ ⟨z, hz, rfl⟩
  exact (le_abs_self _).trans (hC z hz)

/-- Comparison of the solution with another function with the same Laplacian. -/
theorem IsVoltage.abs_sub_le (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty)
    (hε : 0 < ε) (hv : ContDiffOn ℝ 2 v (region P ε)) (hΔ : ∀ z ∈ region P ε, Δ v z = 1)
    (hc : ContinuousOn v (closure (region P ε))) (hb : ∃ C : ℝ, ∀ z ∈ region P ε, |v z| ≤ C)
    (hM : ∀ z ∈ frontier (region P ε), |v z| ≤ M) :
    ∀ z ∈ closure (region P ε), |u z - v z| ≤ M := by
  have hΩ := hP.isOpen_region ε
  obtain ⟨C, hC⟩ := hu.bounded
  obtain ⟨C', hC'⟩ := hb
  have hcd : ∀ {w : ℂ → ℝ}, ContDiffOn ℝ 2 w (region P ε) → ∀ z ∈ region P ε,
      ContDiffAt ℝ 2 w z := fun hw z hz ↦ hw.contDiffAt (hΩ.mem_nhds hz)
  have key : ∀ f g : ℂ → ℝ, ContDiffOn ℝ 2 f (region P ε) → ContDiffOn ℝ 2 g (region P ε) →
      (∀ z ∈ region P ε, Δ f z = 1) → (∀ z ∈ region P ε, Δ g z = 1) →
      ContinuousOn f (closure (region P ε)) → ContinuousOn g (closure (region P ε)) →
      (∃ K, ∀ z ∈ region P ε, |f z - g z| ≤ K) →
      (∀ z ∈ frontier (region P ε), f z - g z ≤ M) →
      ∀ z ∈ closure (region P ε), f z - g z ≤ M := by
    intro f g hf hg hΔf hΔg hfc hgc ⟨K, hK⟩ hfr
    refine hP.le_of_laplacian_nonneg hne hε (hf.sub hg) (fun z hz ↦ ?_) (hfc.sub hgc)
      ⟨K, ?_⟩ hfr
    · have h : Δ (f - g) z = Δ f z - Δ g z := (hcd hf z hz).laplacian_sub (hcd hg z hz)
      change 0 ≤ Δ (f - g) z
      rw [h, hΔf z hz, hΔg z hz, sub_self]
    · rintro _ ⟨z, hz, rfl⟩
      exact (le_abs_self _).trans (hK z hz)
  have hbd : ∀ z ∈ region P ε, |u z - v z| ≤ C + C' := fun z hz ↦
    (abs_sub _ _).trans (add_le_add (hC z hz) (hC' z hz))
  intro z hz
  rw [abs_sub_le_iff]
  constructor
  · refine key u v hu.contDiffOn hv hu.laplacian_eq hΔ hu.continuousOn hc ⟨_, hbd⟩
      (fun w hw ↦ ?_) z hz
    rw [hu.eq_zero w hw, zero_sub]
    exact (neg_le_abs _).trans (hM w hw)
  · refine key v u hv hu.contDiffOn hΔ hu.laplacian_eq hc hu.continuousOn
      ⟨C + C', fun w hw ↦ by rw [abs_sub_comm]; exact hbd w hw⟩ (fun w hw ↦ ?_) z hz
    rw [hu.eq_zero w hw, sub_zero]
    exact (le_abs_self _).trans (hM w hw)

/-- **Uniqueness** of the solution of (2.1). -/
theorem IsVoltage.eqOn (hu : IsVoltage P ε u) (hv : IsVoltage P ε v) (hP : LocFinite P)
    (hne : P.Nonempty) (hε : 0 < ε) : EqOn u v (closure (region P ε)) := by
  intro z hz
  have h := hu.abs_sub_le hP hne hε hv.contDiffOn hv.laplacian_eq hv.continuousOn hv.bounded
    (M := 0) (fun w hw ↦ by rw [hv.eq_zero w hw, abs_zero]) z hz
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- An isometry `z ↦ T z + c` of the plane which preserves the set of centres transforms solutions
in solutions. -/
theorem IsVoltage.comp_isometry (hu : IsVoltage P ε u) (T : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ)
    (hT : ∀ z, T z + c ∈ P ↔ z ∈ P) : IsVoltage P ε fun z ↦ u (T z + c) := by
  set e : ℂ ≃ₜ ℂ := T.toHomeomorph.trans (Homeomorph.addRight c)
  have hpre : e ⁻¹' region P ε = region P ε :=
    Set.ext fun z ↦ mem_region_isometry_iff T c hT
  have hcl : MapsTo e (closure (region P ε)) (closure (region P ε)) := fun z hz ↦ by
    rwa [← hpre, ← e.preimage_closure] at hz
  have hfr : MapsTo e (frontier (region P ε)) (frontier (region P ε)) := fun z hz ↦ by
    rwa [← hpre, ← e.preimage_frontier] at hz
  have hmaps : MapsTo e (region P ε) (region P ε) := fun z hz ↦
    (mem_region_isometry_iff T c hT).2 hz
  have hed : ContDiff ℝ 2 fun z ↦ T z + c :=
    (T.toContinuousLinearEquiv.contDiff).add contDiff_const
  obtain ⟨C, hC⟩ := hu.bounded
  refine ⟨hu.contDiffOn.comp hed.contDiffOn hmaps, fun z hz ↦ ?_,
    hu.continuousOn.comp e.continuous.continuousOn hcl,
    fun z hz ↦ hu.eq_zero _ (hfr hz), ⟨C, fun z hz ↦ hC _ (hmaps hz)⟩⟩
  have h1 : (fun z ↦ u (T z + c)) = (fun w ↦ u (w + c)) ∘ T := rfl
  rw [h1, TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
    TauCeti.laplacian_comp_add_right]
  exact hu.laplacian_eq _ (hmaps hz)

/-- The solution has the symmetries of the set of centres. -/
theorem IsVoltage.apply_isometry (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty)
    (hε : 0 < ε) (T : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (hT : ∀ z, T z + c ∈ P ↔ z ∈ P) {z : ℂ}
    (hz : z ∈ closure (region P ε)) : u (T z + c) = u z :=
  (hu.comp_isometry T c hT).eqOn hu hP hne hε hz

/-- The derivative of the solution has the symmetries of the set of centres. -/
theorem IsVoltage.fderiv_isometry (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty)
    (hε : 0 < ε) (T : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (hT : ∀ z, T z + c ∈ P ↔ z ∈ P) {z : ℂ}
    (hz : z ∈ region P ε) (v : ℂ) : fderiv ℝ u (T z + c) (T v) = fderiv ℝ u z v := by
  have hΩ := hP.isOpen_region ε
  have hz' : T z + c ∈ region P ε := (mem_region_isometry_iff T c hT).2 hz
  have h1 : (fun w ↦ u (T w + c)) =ᶠ[𝓝 z] u :=
    eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦
      hu.apply_isometry hP hne hε T c hT (subset_closure hw)
  have h2 : HasFDerivAt u (fderiv ℝ u (T z + c)) (T z + c) :=
    ((hu.contDiffOn.contDiffAt (hΩ.mem_nhds hz')).differentiableAt (by norm_num)).hasFDerivAt
  have h3 : HasFDerivAt (fun w ↦ T w + c)
      (T.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) z :=
    T.toContinuousLinearEquiv.hasFDerivAt.add_const c
  have h4 := (h2.comp z h3).fderiv
  rw [← h1.fderiv_eq]
  exact (DFunLike.congr_fun h4 v).symm

/-- **The scaling law of Section 2.** -/
theorem IsVoltage.scale (hu : IsVoltage P ε u) {r : ℝ} (hr : 0 < r) :
    IsVoltage ((fun z ↦ r * z) '' P) (r * ε) fun w ↦ r ^ 2 * u (w / r) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set e : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ (r : ℂ)⁻¹ (inv_ne_zero hr')
  have hmem : ∀ w, e w ∈ region P ε ↔ w ∈ region ((fun z ↦ r * z) '' P) (r * ε) := by
    intro w
    simp only [mem_region_iff, forall_mem_image]
    refine forall₂_congr fun a _ ↦ ?_
    have h : w - r * a = r * (e w - a) := by
      simp [e]; field_simp
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_lt_mul_iff_right₀ hr]
  have hpre : e ⁻¹' region P ε = region ((fun z ↦ r * z) '' P) (r * ε) := Set.ext hmem
  have hcl : MapsTo e (closure (region ((fun z ↦ r * z) '' P) (r * ε)))
      (closure (region P ε)) := fun z hz ↦ by
    rwa [← hpre, ← e.preimage_closure] at hz
  have hfr : MapsTo e (frontier (region ((fun z ↦ r * z) '' P) (r * ε)))
      (frontier (region P ε)) := fun z hz ↦ by
    rwa [← hpre, ← e.preimage_frontier] at hz
  have hmaps : MapsTo e (region ((fun z ↦ r * z) '' P) (r * ε)) (region P ε) :=
    fun w hw ↦ (hmem w).2 hw
  have hfun : (fun w : ℂ ↦ r ^ 2 * u (w / r)) = fun w ↦ r ^ 2 * u (e w) := by
    simp [e, div_eq_mul_inv]
  have hed : ContDiff ℝ 2 e := contDiff_id.mul contDiff_const
  obtain ⟨C, hC⟩ := hu.bounded
  rw [hfun]
  refine ⟨contDiffOn_const.mul (hu.contDiffOn.comp hed.contDiffOn hmaps), fun w hw ↦ ?_,
    continuousOn_const.mul (hu.continuousOn.comp e.continuous.continuousOn hcl),
    fun w hw ↦ by simp [hu.eq_zero _ (hfr hw)], ⟨r ^ 2 * C, fun w hw ↦ ?_⟩⟩
  · have h1 : (fun w ↦ r ^ 2 * u (e w)) =
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (r ^ 2) (pow_ne_zero 2 hr.ne')) : ℝ ≃L[ℝ] ℝ) ∘
          fun w : ℂ ↦ u (r⁻¹ • w) := by
      ext w
      simp [e, mul_comm, Units.smul_def]
    have h2 : r⁻¹ • w = e w := by simp [e, mul_comm]
    rw [h1, InnerProductSpace.laplacian_CLE_comp_left, Function.comp_apply,
      TauCeti.laplacian_comp_smul_right]
    simp only [h2, hu.laplacian_eq _ (hmaps hw), ContinuousLinearEquiv.smulLeft_apply_apply,
      Units.smul_def, Units.val_mk0, smul_eq_mul, mul_one]
    field_simp
  · rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (hC _ (hmaps hw)) (sq_nonneg r)

end VoltageDrop
