/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Boundary

/-!
# A minimum principle for derivatives of the solution

The derivatives of the solution are harmonic. The minimum principle is used in regions with parts of
the boundary where an even reflection is possible, or where the derivative of the function in an
oblique direction is known. See `blueprint/D_location.md`.

## Implementation notes

The derivative of a harmonic function `Re F` is harmonic because it is `Re (F' v)`; this is used
instead of the commutation of `Δ` with directional derivatives. The case of the minimum principle
needed in the two lattices (a derivative plus a concave parabola has no local minimum between the
pads) is `IsVoltage.not_isLocalMin_fderiv_add`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {P : Set ℂ} {ε : ℝ} {u : ℂ → ℝ}

/-- A real linear form is harmonic. -/
private theorem laplacian_clm (L : ℂ →L[ℝ] ℝ) (z : ℂ) : Δ (L : ℂ → ℝ) z = 0 := by
  have h : fderiv ℝ (L : ℂ → ℝ) = fun _ ↦ L := funext fun x ↦ L.fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply, h]

/-- The derivative of `|z|² / 4`. -/
private theorem hasFDerivAt_norm_sq_div (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2 / 4) ((1 / 2 : ℝ) • innerSL ℝ z) z := by
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.mul_const (1 / 4 : ℝ)
  have e : (fun w : ℂ ↦ ‖w‖ ^ 2 / 4) = fun w ↦ ‖w‖ ^ 2 * (1 / 4) := by
    ext w; ring
  have e' : (1 / 2 : ℝ) • innerSL ℝ z = (1 / 4 : ℝ) • (2 • innerSL ℝ z) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  rw [e, e']; exact h

/-- The Laplacian of `|z|² / 4` is `1`. -/
private theorem laplacian_norm_sq_div (z : ℂ) : Δ (fun w : ℂ ↦ (‖w‖ ^ 2 / 4 : ℝ)) z = (1 : ℝ) := by
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (1 / 2 : ℝ) • innerSL ℝ
  have h : fderiv ℝ (fun w : ℂ ↦ (‖w‖ ^ 2 / 4 : ℝ)) = ⇑B :=
    funext fun x ↦ (hasFDerivAt_norm_sq_div x).fderiv
  have hBv : ∀ v : ℂ, B v v = ‖v‖ ^ 2 / 2 := fun v ↦ by
    change (1 / 2 : ℝ) * ⟪v, v⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq]; ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, h, B.fderiv, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hBv, hBv, norm_one, norm_I]
  norm_num

/-- `u - |z|² / 4` is harmonic between the pads. -/
private theorem IsVoltage.harmonicAt_sub (hu : IsVoltage P ε u) (hP : LocFinite P) {z : ℂ}
    (hz : z ∈ region P ε) :
    InnerProductSpace.HarmonicAt (fun w ↦ u w - ‖w‖ ^ 2 / 4) z := by
  have hsq : ∀ w : ℂ, ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2 / 4) w := fun w ↦
    ((contDiff_norm_sq ℝ).contDiffAt).div_const _
  have hcd : ∀ w ∈ region P ε, ContDiffAt ℝ 2 u w := fun w hw ↦
    hu.contDiffOn.contDiffAt ((hP.isOpen_region ε).mem_nhds hw)
  refine ⟨(hcd z hz).sub (hsq z), ?_⟩
  filter_upwards [(hP.isOpen_region ε).mem_nhds hz] with w hw
  change Δ (u - fun w : ℂ ↦ (‖w‖ ^ 2 / 4 : ℝ)) w = (0 : ℝ)
  rw [(hcd w hw).laplacian_sub (hsq w), hu.laplacian_eq w hw, laplacian_norm_sq_div, sub_self]

/-- The derivatives of a harmonic function are harmonic. -/
private theorem harmonicAt_fderiv {f : ℂ → ℝ} {z : ℂ} (hf : InnerProductSpace.HarmonicAt f z)
    (v : ℂ) : InnerProductSpace.HarmonicAt (fun w ↦ fderiv ℝ f w v) z := by
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually
  obtain ⟨F, hF, hFf⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (f := f) (z := z) (R := R) hb
  have hz : z ∈ ball z R := mem_ball_self hR
  have hG : AnalyticAt ℂ (fun w ↦ deriv F w * v) z := (hF z hz).deriv.mul analyticAt_const
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 hG.harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have h1 : f =ᶠ[𝓝 w] fun y ↦ (F y).re :=
    (eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy ↦ (hFf hy).symm)
  have h2 : HasFDerivAt (fun y ↦ (F y).re)
      (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F w)).restrictScalars ℝ)) w :=
    reCLM.hasFDerivAt.comp w ((hF w hw).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [h1.fderiv_eq, h2.fderiv]
  simp [mul_comm]

/-- The solution is smooth between the pads. -/
theorem IsVoltage.contDiffAt (hu : IsVoltage P ε u) (hP : LocFinite P) {z : ℂ}
    (hz : z ∈ region P ε) (n : ℕ) : ContDiffAt ℝ n u z := by
  have h1 : ContDiffAt ℝ n (fun w ↦ u w - ‖w‖ ^ 2 / 4) z :=
    (HarmonicAt.analyticAt (hu.harmonicAt_sub hP hz)).contDiffAt
  have h2 : ContDiffAt ℝ n (fun w : ℂ ↦ ‖w‖ ^ 2 / 4) z :=
    ((contDiff_norm_sq ℝ).contDiffAt).div_const _
  exact (h1.add h2).congr_of_eventuallyEq (.of_forall fun w ↦ by simp)

/-- The derivatives of the solution are harmonic. -/
theorem IsVoltage.laplacian_fderiv (hu : IsVoltage P ε u) (hP : LocFinite P) {z : ℂ}
    (hz : z ∈ region P ε) (v : ℂ) : Δ (fun w ↦ fderiv ℝ u w v) z = 0 := by
  set w : ℂ → ℝ := fun w ↦ u w - ‖w‖ ^ 2 / 4
  set L : ℂ →L[ℝ] ℝ := (1 / 2 : ℝ) • innerSL ℝ v
  have h1 := harmonicAt_fderiv (hu.harmonicAt_sub hP hz) v
  have h2 : ContDiffAt ℝ 2 (L : ℂ → ℝ) z := L.contDiff.contDiffAt
  have e : (fun y ↦ fderiv ℝ u y v) =ᶠ[𝓝 z] (fun y ↦ fderiv ℝ w y v) + (L : ℂ → ℝ) := by
    filter_upwards [(hP.isOpen_region ε).mem_nhds hz] with y hy
    have hd : DifferentiableAt ℝ u y := (hu.contDiffAt hP hy 1).differentiableAt one_ne_zero
    have h3 := (hd.hasFDerivAt.sub (hasFDerivAt_norm_sq_div y)).fderiv
    have h4 : fderiv ℝ w y = fderiv ℝ u y - (1 / 2 : ℝ) • innerSL ℝ y := h3
    have h5 : ((1 / 2 : ℝ) • innerSL ℝ y) v = L y := by
      change (1 / 2 : ℝ) * ⟪y, v⟫_ℝ = (1 / 2 : ℝ) * ⟪v, y⟫_ℝ
      rw [real_inner_comm]
    rw [Pi.add_apply, h4, ← h5]
    exact (sub_add_cancel _ _).symm
  rw [(InnerProductSpace.laplacian_congr_nhds e).eq_of_nhds, h1.1.laplacian_add h2,
    laplacian_clm, add_zero]
  exact h1.2.eq_of_nhds

/-- A function with negative Laplacian at `z` does not have a local minimum at `z`. -/
theorem not_isLocalMin_of_laplacian_neg {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hΔ : Δ f z < 0) : ¬IsLocalMin f z := by
  intro hmin
  have hsum : Δ f z = fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I := by
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  obtain ⟨e, he⟩ : ∃ e : ℂ, fderiv ℝ (fderiv ℝ f) z e e < 0 := by
    by_contra h
    push Not at h
    exact (add_nonneg (h 1) (h I)).not_gt (hsum ▸ hΔ)
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ z + t • e) e t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const e).const_add z
  have hz0 : z + (0 : ℝ) • e = z := by simp
  have ht : Tendsto (fun t : ℝ ↦ z + t • e) (𝓝 0) (𝓝 z) := by
    simpa only [hz0] using (hline 0).continuousAt.tendsto
  set g : ℝ → ℝ := fun t ↦ f (z + t • e)
  have hder : deriv g =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (z + t • e) e := by
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t htf
    exact ((htf.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have h2 : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) z e e := by
    rw [hder.deriv_eq]
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + (0 : ℝ) • e) := by
      rw [hz0]
      exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (z + t • e))
        (fderiv ℝ (fderiv ℝ f) z e) 0 := hd.comp_hasDerivAt (0 : ℝ) (hline 0)
    exact ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).deriv
  have hgmin : IsLocalMin g 0 := by
    have : IsLocalMin f (z + (0 : ℝ) • e) := by rwa [hz0]
    exact this.comp_continuous (g := fun t : ℝ ↦ z + t • e) (hline 0).continuousAt
  have hgc : ContinuousAt g 0 := by
    have : ContinuousAt f (z + (0 : ℝ) • e) := by rw [hz0]; exact hf.continuousAt
    exact this.comp (f := fun t : ℝ ↦ z + t • e) (hline 0).continuousAt
  have hmax := isLocalMax_of_deriv_deriv_neg (h2 ▸ he) hgmin.deriv_eq_zero hgc
  have hconst : g =ᶠ[𝓝 0] fun _ ↦ g 0 := by
    filter_upwards [hgmin, hmax] with t h1 h2 using le_antisymm h2 h1
  have h0 : deriv (deriv g) 0 = 0 := by
    have : deriv g =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hconst.eventuallyEq_nhds] with t ht
      rw [ht.deriv_eq, deriv_const]
    rw [this.deriv_eq, deriv_const]
  exact he.ne (h2 ▸ h0)

/-- The derivative along a line of a first derivative of the solution. -/
theorem IsVoltage.hasDerivAt_fderiv_line (hu : IsVoltage P ε u) (hP : LocFinite P) {z : ℂ}
    (hz : z ∈ region P ε) (e w : ℂ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (z + s • e) w) (fderiv ℝ (fderiv ℝ u) z e w) 0 := by
  have hf := hu.contDiffAt hP hz 2
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) (z + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (z + s • e)) (fderiv ℝ (fderiv ℝ u) z e) 0 :=
    hd.comp_hasDerivAt (0 : ℝ) hline
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3

/-- A derivative of the solution plus a small concave parabola has no local minimum between the
pads. -/
theorem IsVoltage.not_isLocalMin_fderiv_add (hu : IsVoltage P ε u) (hP : LocFinite P) {z : ℂ}
    (hz : z ∈ region P ε) (v : ℂ) {δ : ℝ} (hδ : 0 < δ) (C a : ℝ) (L : ℂ →L[ℝ] ℝ)
    (hL : 0 < L 1 ^ 2 + L I ^ 2) :
    ¬IsLocalMin (fun w ↦ fderiv ℝ u w v + δ * (C - (L w - a) ^ 2)) z := by
  set p : ℂ → ℝ := fun w ↦ δ * (C - (L w - a) ^ 2)
  have hpc : ContDiff ℝ 2 p :=
    contDiff_const.mul (contDiff_const.sub ((L.contDiff.sub contDiff_const).pow 2))
  have hfc : ContDiffAt ℝ 2 (fun w ↦ fderiv ℝ u w v) z :=
    ((hu.contDiffAt hP hz 3).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have h1 : fderiv ℝ p = fun y ↦ (δ * -(2 * (L y - a))) • L := by
    funext y
    have h := (((L.hasFDerivAt (x := y)).sub_const a).pow 2 |>.const_sub C).const_mul δ
    rw [h.fderiv]
    ext w
    simp; ring
  have h2 : HasFDerivAt (fun y ↦ (δ * -(2 * (L y - a))) • L)
      (((-(2 * δ)) • L).smulRight L) z := by
    have h := (((L.hasFDerivAt (x := z)).sub_const a).const_mul (-(2 * δ))).smul_const L
    have e : (fun y ↦ (δ * -(2 * (L y - a))) • L) = fun y ↦ (-(2 * δ) * (L y - a)) • L := by
      funext y; congr 1; ring
    rw [e]; exact h
  have hΔp : Δ p z = -(2 * δ) * (L 1 ^ 2 + L I ^ 2) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, h1, h2.fderiv, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change -(2 * δ) * L 1 * L 1 + -(2 * δ) * L I * L I = _
    ring
  refine not_isLocalMin_of_laplacian_neg (hfc.add hpc.contDiffAt) ?_
  change Δ ((fun w ↦ fderiv ℝ u w v) + p) z < 0
  rw [hfc.laplacian_add hpc.contDiffAt, hu.laplacian_fderiv hP hz v, hΔp, zero_add]
  exact mul_neg_of_neg_of_pos (by linarith) hL

/-- **Section 2**: the voltage between the pads is negative. -/
theorem IsVoltage.neg (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty) (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ region P ε) : u z < 0 := by
  refine lt_of_le_of_ne (hu.nonpos hP hne hε z (subset_closure hz)) fun h0 ↦ ?_
  have hmin : IsLocalMin (-u) z := by
    filter_upwards [(hP.isOpen_region ε).mem_nhds hz] with w hw
    simpa [h0] using hu.nonpos hP hne hε w (subset_closure hw)
  refine not_isLocalMin_of_laplacian_neg (hu.contDiffAt hP hz 2).neg ?_ hmin
  have : Δ (-u) z = -Δ u z := by
    rw [InnerProductSpace.laplacian_neg]; rfl
  change Δ (-u) z < 0
  rw [this, hu.laplacian_eq z hz]
  norm_num

/-- **Minimum principle.** Let `K` be a compact set of points at distance at least `ε` from the
centres of the pads, which are disjoint. Let `f` be a derivative of the solution and `p` a bounded
function such that, for small `δ > 0`, no point of `K` between the pads is a minimum in `K` of
`f + δ p` with negative value. If `f` has nonnegative limits at the points of `K` on the boundary of
the pads, then `f ≥ 0` on `K`. -/
theorem IsVoltage.fderiv_nonneg_of_forall_not_isMinOn (hu : IsVoltage P ε u) (hP : LocFinite P)
    (hε : 0 < ε) (hsep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 2 * ε < ‖a - b‖) {K : Set ℂ}
    (hK : IsCompact K) (hKP : ∀ z ∈ K, ∀ a ∈ P, ε ≤ ‖z - a‖) {v : ℂ} {p : ℂ → ℝ}
    (hp : Continuous p) (hp0 : ∀ z ∈ K, 0 ≤ p z)
    (harc : ∀ z ∈ K, ∀ a ∈ P, ‖z - a‖ = ε → ⟪z - a, v⟫_ℝ ≤ 0)
    (hmin : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ K ∩ region P ε, fderiv ℝ u z v + δ * p z < 0 →
      ¬IsMinOn (fun w ↦ fderiv ℝ u w v + δ * p w) (K ∩ region P ε) z) :
    ∀ z ∈ K ∩ region P ε, 0 ≤ fderiv ℝ u z v := by
  intro z₀ hz₀
  by_contra hneg
  rw [not_le] at hneg
  have hO := hP.isOpen_region ε
  have hKc : K ⊆ closure (region P ε) := fun z hz ↦
    hP.mem_closure_region hε hsep (hKP z hz)
  set f : ℂ → ℝ := fun w ↦ fderiv ℝ u w v
  set F := extendFrom (region P ε) f
  have hin : ∀ x ∈ region P ε, Tendsto f (𝓝[region P ε] x) (𝓝 (f x)) := fun x hx ↦ by
    have h1 : ContinuousAt (fderiv ℝ u) x :=
      ((hu.contDiffAt hP hx 2).fderiv_right (m := 1) (by norm_num)).continuousAt
    exact (h1.clm_apply continuousAt_const).continuousWithinAt
  have hFin : ∀ x ∈ region P ε, F x = f x := fun x hx ↦
    extendFrom_eq (subset_closure hx) (hin x hx)
  have hbd : ∀ x ∈ K, x ∉ region P ε →
      ∃ y ≥ (0 : ℝ), Tendsto f (𝓝[region P ε] x) (𝓝 y) := fun x hx hxr ↦ by
    have hfr : x ∈ frontier (region P ε) := by
      rw [frontier, hO.interior_eq]; exact ⟨hKc hx, hxr⟩
    obtain ⟨a, ha, hxa⟩ := hP.exists_norm_sub_eq hfr
    obtain ⟨g, hg, ht⟩ := hu.exists_tendsto_fderiv hP hε ha (hsep a ha) hxa
    exact ⟨_, mul_nonneg_of_nonpos_of_nonpos hg (harc x hx a ha hxa), ht v⟩
  have hFc : ContinuousOn F K := continuousOn_extendFrom hKc fun x hx ↦ by
    by_cases hxr : x ∈ region P ε
    · exact ⟨_, hin x hxr⟩
    · obtain ⟨y, -, hy⟩ := hbd x hx hxr
      exact ⟨y, hy⟩
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, f z₀ + δ * p z₀ < 0 := by
    have : Tendsto (fun δ : ℝ ↦ f z₀ + δ * p z₀) (𝓝 0) (𝓝 (f z₀ + 0 * p z₀)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const hneg
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := ((hsmall.and hmin).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  obtain ⟨z₁, hz₁, hz₁min⟩ := hK.exists_isMinOn ⟨z₀, hz₀.1⟩
    (hFc.add (continuous_const.mul hp).continuousOn : ContinuousOn (fun w ↦ F w + δ * p w) K)
  have hz₁min : ∀ w ∈ K, F z₁ + δ * p z₁ ≤ F w + δ * p w := fun w hw ↦
    isMinOn_iff.1 hz₁min w hw
  have hlt : F z₁ + δ * p z₁ < 0 := by
    refine (hz₁min z₀ hz₀.1).trans_lt ?_
    rwa [hFin z₀ hz₀.2]
  have hz₁r : z₁ ∈ region P ε := by
    by_contra hc
    obtain ⟨y, hy, ht⟩ := hbd z₁ hz₁ hc
    have e : F z₁ = y := extendFrom_eq (hKc hz₁) ht
    have := mul_nonneg hδ.le (hp0 z₁ hz₁)
    linarith
  rw [hFin z₁ hz₁r] at hlt
  refine h2 z₁ ⟨hz₁, hz₁r⟩ hlt (isMinOn_iff.2 fun w hw ↦ ?_)
  have := hz₁min w hw.1
  rwa [hFin w hw.2, hFin z₁ hz₁r] at this

end VoltageDrop
