/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Maximum
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence

/-!
# Existence of the solution

Perron's method in the intersections of the domain with large discs, and passage to the limit with
the barrier `log (|z - a| / ε)`. See `blueprint/C_dirichlet.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {P : Set ℂ} {ε C : ℝ}

/-- A harmonic function in a bounded open set is bounded by the bound of its boundary values. -/
private theorem abs_le_of_frontier {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {f h : ℂ → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f U) (hfc : ContinuousOn f (closure U))
    (hh : InnerProductSpace.HarmonicOnNhd h U) (hhc : ContinuousOn h (closure U))
    (hle : ∀ x ∈ frontier U, |f x| ≤ h x) : ∀ x ∈ closure U, |f x| ≤ h x := by
  intro x hx
  have h1 := hf.subharmonicOn.le_of_le_frontier hU hUb hfc hh hhc
    (fun y hy ↦ (le_abs_self _).trans (hle y hy)) x hx
  have h2 := hf.neg.subharmonicOn.le_of_le_frontier hU hUb hfc.neg hh hhc
    (fun y hy ↦ (neg_le_abs _).trans (hle y hy)) x hx
  exact abs_le'.2 ⟨h1, h2⟩

/-- Exterior disc barrier at a point on the boundary of a pad. -/
private theorem barrier_pad {U : Set ℂ} {a ξ : ℂ} (hε : 0 < ε) (hξ : ‖ξ - a‖ = ε)
    (hU : ∀ x ∈ closure U, ε ≤ ‖x - a‖) : ∃ w, TauCeti.IsBarrier U ξ w := by
  set y : ℂ := a + (ξ - a) / 2 with hy
  have hξy : ξ - y = (ξ - a) / 2 := by rw [hy]; ring
  have hnξ : ‖ξ - y‖ = ε / 2 := by rw [hξy, norm_div, hξ, RCLike.norm_ofNat]
  refine ⟨_, TauCeti.isBarrier_log_norm_sub (y := y) Complex.finrank_real_complex ?_ ?_⟩
  · intro h
    rw [← h, sub_self, norm_zero] at hnξ
    linarith
  · intro x hx hxξ
    rw [dist_eq_norm, dist_eq_norm, hnξ]
    have h1 := hU x hx
    have h2 : 0 < ‖(x - a) - (ξ - a)‖ ^ 2 := by
      rw [sub_sub_sub_cancel_right]
      have := norm_pos_iff.2 (sub_ne_zero.2 hxξ)
      positivity
    have h3 : x - y = (x - a) - (ξ - a) / 2 := by rw [hy]; ring
    rw [norm_sub_sq_real] at h2
    have h4 : (ε / 2) ^ 2 < ‖x - y‖ ^ 2 := by
      rw [h3, norm_sub_sq_real, norm_div, RCLike.norm_ofNat, div_eq_inv_mul (ξ - a),
        show (2 : ℂ)⁻¹ = ((2 : ℝ)⁻¹ : ℝ) by norm_num, ← Complex.real_smul,
        real_inner_smul_right, hξ]
      rw [hξ] at h2
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h4

/-- Exterior disc barrier at a point of the large circle. -/
private theorem barrier_disc {U : Set ℂ} {a ξ : ℂ} {R : ℝ} (hR : 0 < R) (hξ : ‖ξ - a‖ = R)
    (hU : ∀ x ∈ closure U, ‖x - a‖ ≤ R) : ∃ w, TauCeti.IsBarrier U ξ w := by
  set y : ℂ := a + (2 : ℝ) • (ξ - a) with hy
  have hξy : ξ - y = -(ξ - a) := by rw [hy, two_smul]; ring
  have hnξ : ‖ξ - y‖ = R := by rw [hξy, norm_neg, hξ]
  refine ⟨_, TauCeti.isBarrier_log_norm_sub (y := y) Complex.finrank_real_complex ?_ ?_⟩
  · intro h
    rw [← h, sub_self, norm_zero] at hnξ
    linarith
  · intro x hx hxξ
    rw [dist_eq_norm, dist_eq_norm, hnξ]
    have h1 := hU x hx
    have h2 : 0 < ‖(x - a) - (ξ - a)‖ ^ 2 := by
      rw [sub_sub_sub_cancel_right]
      have := norm_pos_iff.2 (sub_ne_zero.2 hxξ)
      positivity
    have h3 : x - y = (x - a) - (2 : ℝ) • (ξ - a) := by rw [hy]; ring
    rw [norm_sub_sq_real] at h2
    have h4 : R ^ 2 < ‖x - y‖ ^ 2 := by
      rw [h3, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_ofNat, hξ]
      rw [hξ] at h2
      nlinarith [norm_nonneg (x - a)]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h4

/-- The solution of the Dirichlet problem in the part of the domain inside a large disc. -/
private theorem exists_harmonic_inter_ball (hP : LocFinite P) (hε : 0 < ε) {a : ℂ}
    {G : ℂ → ℝ} (hG : Continuous G) (hGC : ∀ z, |G z| ≤ C) {R : ℝ} (hR : 0 < R) :
    ∃ f : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd f (region P ε ∩ ball a R) ∧
      ContinuousOn f (closure (region P ε ∩ ball a R)) ∧
      EqOn f G (frontier (region P ε ∩ ball a R)) ∧
      ∀ z ∈ closure (region P ε ∩ ball a R), |f z| ≤ C := by
  set U := region P ε ∩ ball a R
  have hUo : IsOpen U := (hP.isOpen_region ε).inter isOpen_ball
  have hUb : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
  have hreg : ∀ ξ ∈ frontier U, ∃ w, TauCeti.IsBarrier U ξ w := by
    intro ξ hξ
    rcases frontier_inter_subset _ _ hξ with ⟨h1, -⟩ | ⟨-, h2⟩
    · obtain ⟨b, hb, hbε⟩ := hP.exists_norm_sub_eq h1
      exact barrier_pad hε hbε fun x hx ↦
        le_norm_sub_of_mem_closure (closure_mono inter_subset_left hx) b hb
    · refine barrier_disc (a := a) hR ?_ fun x hx ↦ ?_
      · rw [← dist_eq_norm]; exact frontier_ball_subset_sphere h2
      · rw [← dist_eq_norm]
        exact closure_ball_subset_closedBall (closure_mono inter_subset_right hx)
  obtain ⟨f, hf, hfc, hfG⟩ := TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier
    hUo hUb hreg hG.continuousOn
  refine ⟨f, hf, hfc, hfG, ?_⟩
  exact abs_le_of_frontier hUo hUb (h := fun _ ↦ C) hf hfc
    (fun x _ ↦ InnerProductSpace.harmonicAt_const C) continuousOn_const
    fun x hx ↦ by rw [hfG hx]; exact hGC x

/-- Two solutions in discs of different radii differ little near the centre. -/
private theorem abs_sub_le_log (hP : LocFinite P) (hε : 0 < ε) {a : ℂ} (ha : a ∈ P)
    {G f₁ f₂ : ℂ → ℝ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (hR₁ : ε < R₁) (hC : 0 ≤ C)
    (hf₁ : InnerProductSpace.HarmonicOnNhd f₁ (region P ε ∩ ball a R₁))
    (hc₁ : ContinuousOn f₁ (closure (region P ε ∩ ball a R₁)))
    (hG₁ : EqOn f₁ G (frontier (region P ε ∩ ball a R₁)))
    (hb₁ : ∀ z ∈ closure (region P ε ∩ ball a R₁), |f₁ z| ≤ C)
    (hf₂ : InnerProductSpace.HarmonicOnNhd f₂ (region P ε ∩ ball a R₂))
    (hc₂ : ContinuousOn f₂ (closure (region P ε ∩ ball a R₂)))
    (hG₂ : EqOn f₂ G (frontier (region P ε ∩ ball a R₂)))
    (hb₂ : ∀ z ∈ closure (region P ε ∩ ball a R₂), |f₂ z| ≤ C) :
    ∀ z ∈ closure (region P ε ∩ ball a R₁),
      |f₂ z - f₁ z| ≤ 2 * C / Real.log (R₁ / ε) * (Real.log ‖z - a‖ - Real.log ε) := by
  set U := region P ε ∩ ball a R₁
  have hUo : IsOpen U := (hP.isOpen_region ε).inter isOpen_ball
  have hsub : U ⊆ region P ε ∩ ball a R₂ := inter_subset_inter_right _ (ball_subset_ball hR)
  have hL : 0 < Real.log (R₁ / ε) := Real.log_pos ((one_lt_div hε).2 hR₁)
  have hge : ∀ x ∈ closure U, ε ≤ ‖x - a‖ := fun x hx ↦
    le_norm_sub_of_mem_closure (closure_mono inter_subset_left hx) a ha
  have hharm : ∀ x ∈ closure U, InnerProductSpace.HarmonicAt
      (fun z ↦ 2 * C / Real.log (R₁ / ε) * (Real.log ‖z - a‖ - Real.log ε)) x := by
    intro x hx
    have h1 : InnerProductSpace.HarmonicAt (fun z ↦ Real.log ‖z - a‖) x :=
      (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
        (norm_pos_iff.1 (hε.trans_le (hge x hx)))
    exact (h1.sub (InnerProductSpace.harmonicAt_const (Real.log ε))).const_smul
      (c := 2 * C / Real.log (R₁ / ε))
  refine abs_le_of_frontier (f := fun z ↦ f₂ z - f₁ z) hUo
    (isBounded_ball.subset inter_subset_right)
    (fun x hx ↦ (hf₂ x (hsub hx)).sub (hf₁ x hx)) ((hc₂.mono (closure_mono hsub)).sub hc₁)
    (fun x hx ↦ hharm x (subset_closure hx))
    (fun x hx ↦ (hharm x hx).1.continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hxc : x ∈ closure U := frontier_subset_closure hx
  rcases frontier_inter_subset _ _ hx with ⟨h1, -⟩ | ⟨-, h2⟩
  · have h3 : x ∈ frontier (region P ε ∩ ball a R₂) := by
      rw [((hP.isOpen_region ε).inter isOpen_ball).frontier_eq]
      rw [(hP.isOpen_region ε).frontier_eq] at h1
      exact ⟨closure_mono hsub hxc, fun h ↦ h1.2 h.1⟩
    have h4 : 0 ≤ Real.log ‖x - a‖ - Real.log ε :=
      sub_nonneg.2 (Real.log_le_log hε (hge x hxc))
    rw [hG₂ h3, hG₁ hx, sub_self, abs_zero]
    positivity
  · have h3 : ‖x - a‖ = R₁ := by
      rw [← dist_eq_norm]; exact frontier_ball_subset_sphere h2
    rw [h3, ← Real.log_div (hε.trans hR₁).ne' hε.ne', div_mul_cancel₀ _ hL.ne', two_mul]
    exact (abs_sub _ _).trans
      (add_le_add (hb₂ x (closure_mono hsub hxc)) (hb₁ x hxc))

/-- Bounded continuous boundary values extend to the plane with the same bound. -/
private theorem exists_extension {s : Set ℂ} (hs : IsClosed s) {g : ℂ → ℝ}
    (hg : ContinuousOn g s) (hC0 : 0 ≤ C) (hC : ∀ z ∈ s, |g z| ≤ C) :
    ∃ G : ℂ → ℝ, Continuous G ∧ (∀ z, |G z| ≤ C) ∧ EqOn G g s := by
  set g' : BoundedContinuousFunction s ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (s.domRestrict g) hg.domRestrict C (fun x ↦ hC x x.property)
  obtain ⟨G, hG, hGg⟩ :=
    BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed g' hs
  refine ⟨G, G.continuous, fun z ↦ ?_, fun z hz ↦ DFunLike.congr_fun hGg ⟨z, hz⟩⟩
  refine (G.norm_coe_le_norm z).trans (hG.trans_le ?_)
  exact (BoundedContinuousFunction.norm_le hC0).2 fun x ↦ hC x x.property

/-- A sequence of functions whose differences are controlled by the barrier `log (|z - a| / ε)`
divided by its values on large circles converges uniformly on bounded sets. -/
private theorem exists_limit_of_log_bound {s : Set ℂ} {a : ℂ} (hε : 0 < ε) (hC0 : 0 ≤ C)
    (hs : ∀ z ∈ s, ε ≤ ‖z - a‖) {R : ℕ → ℝ} (hRε : ∀ n, ε < R n) (hR : Tendsto R atTop atTop)
    {f : ℕ → ℂ → ℝ} (hcauchy : ∀ n m, n ≤ m → ∀ z ∈ s, ‖z - a‖ < R n →
      |f m z - f n z| ≤ 2 * C / Real.log (R n / ε) * (Real.log ‖z - a‖ - Real.log ε)) :
    ∃ F : ℂ → ℝ, (∀ z ∈ s, Tendsto (fun n ↦ f n z) atTop (𝓝 (F z))) ∧
      ∀ z₀ : ℂ, TendstoUniformlyOn f F atTop (s ∩ ball z₀ 1) := by
  have hlog : Tendsto (fun n ↦ Real.log (R n / ε)) atTop atTop :=
    Real.tendsto_log_atTop.comp (hR.atTop_div_const hε)
  have hb0 : ∀ c : ℝ, Tendsto (fun n ↦ 2 * C / Real.log (R n / ε) * c) atTop (𝓝 0) := by
    intro c
    simpa using (hlog.const_div_atTop (2 * C)).mul_const c
  have hlarge : ∀ M : ℝ, ∀ᶠ n in atTop, M < R n := hR.eventually_gt_atTop
  set F : ℂ → ℝ := fun z ↦ limUnder atTop fun n ↦ f n z
  have hlim : ∀ z ∈ s, Tendsto (fun n ↦ f n z) atTop (𝓝 (F z)) := by
    intro z hz
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    refine Metric.cauchySeq_iff'.2 fun η hη ↦ ?_
    obtain ⟨N, hN1, hN2⟩ := ((hlarge ‖z - a‖).and
      ((hb0 (Real.log ‖z - a‖ - Real.log ε)).eventually_lt_const hη)).exists
    exact ⟨N, fun n hn ↦ (hcauchy N n hn z hz hN1).trans_lt hN2⟩
  refine ⟨F, hlim, fun z₀ ↦ ?_⟩
  set M := ‖z₀ - a‖ + 1
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ ?_
  filter_upwards [hlarge M, (hb0 (Real.log M - Real.log ε)).eventually_lt_const hη]
    with n hn1 hn2 z hz
  have hzM : ‖z - a‖ ≤ M := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub z z₀ a
    have h2 := mem_ball_iff_norm.1 hz.2
    linarith
  have hest : |F z - f n z| ≤
      2 * C / Real.log (R n / ε) * (Real.log ‖z - a‖ - Real.log ε) :=
    le_of_tendsto ((hlim z hz.1).sub_const _).abs
      ((eventually_ge_atTop n).mono fun m hm ↦ hcauchy n m hm z hz.1 (hzM.trans_lt hn1))
  rw [Real.dist_eq]
  refine hest.trans_lt (lt_of_le_of_lt ?_ hn2)
  have hL : 0 ≤ Real.log (R n / ε) := Real.log_nonneg ((one_le_div hε).2 (hRε n).le)
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (by positivity)
  exact Real.log_le_log (hε.trans_le (hs z hz.1)) hzM

/-- The Dirichlet problem with bounded continuous boundary values has a bounded solution. -/
theorem LocFinite.exists_harmonicOnNhd (hP : LocFinite P) (hne : P.Nonempty) (hε : 0 < ε)
    {g : ℂ → ℝ} (hg : ContinuousOn g (frontier (region P ε)))
    (hC : ∀ z ∈ frontier (region P ε), |g z| ≤ C) :
    ∃ f : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd f (region P ε) ∧
      ContinuousOn f (closure (region P ε)) ∧ EqOn f g (frontier (region P ε)) ∧
      ∀ z ∈ region P ε, |f z| ≤ C := by
  have hΩ := hP.isOpen_region ε
  rcases (region P ε).eq_empty_or_nonempty with h0 | h0
  · refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp [h0, InnerProductSpace.HarmonicOnNhd]
  obtain ⟨a, ha⟩ := hne
  have haΩ : a ∉ region P ε := fun h ↦ by
    have := mem_region_iff.1 h a ha
    rw [sub_self, norm_zero] at this
    linarith
  have hfr : (frontier (region P ε)).Nonempty :=
    nonempty_frontier_iff.2 ⟨h0, fun h ↦ haΩ (h ▸ mem_univ a)⟩
  have hC0 : 0 ≤ C := hfr.elim fun z hz ↦ (abs_nonneg _).trans (hC z hz)
  obtain ⟨G, hGc, hGC, hGg⟩ := exists_extension isClosed_frontier hg hC0 hC
  set R : ℕ → ℝ := fun n ↦ ε + n + 1 with hRdef
  have hRε : ∀ n, ε < R n := fun n ↦ by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [hRdef]; linarith
  choose f hf hfc hfG hfb using fun n ↦
    exists_harmonic_inter_ball hP hε hGc hGC (hε.trans (hRε n))
  have hmem : ∀ n, ∀ z ∈ closure (region P ε), ‖z - a‖ < R n →
      z ∈ closure (region P ε ∩ ball a (R n)) := fun n z hz hzn ↦ by
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨by rwa [mem_ball, dist_eq_norm], hz⟩
  have hcauchy : ∀ n m, n ≤ m → ∀ z ∈ closure (region P ε), ‖z - a‖ < R n →
      |f m z - f n z| ≤ 2 * C / Real.log (R n / ε) * (Real.log ‖z - a‖ - Real.log ε) :=
    fun n m hnm z hz hzn ↦ abs_sub_le_log hP hε ha (by simp only [hRdef]; gcongr) (hRε n)
      hC0 (hf n) (hfc n) (hfG n)
      (hfb n) (hf m) (hfc m) (hfG m) (hfb m) z (hmem n z hz hzn)
  have hRlim : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨F, hlim, hunif⟩ := exists_limit_of_log_bound (C := C) hε hC0
    (fun z hz ↦ le_norm_sub_of_mem_closure hz a ha) hRε hRlim hcauchy
  have hlarge : ∀ M : ℝ, ∀ᶠ n in atTop, M < R n := hRlim.eventually_gt_atTop
  have hharm : InnerProductSpace.HarmonicOnNhd F (region P ε) := by
    intro z₀ hz₀
    set U := region P ε ∩ ball z₀ 1
    have hUo : IsOpen U := hΩ.inter isOpen_ball
    refine TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn (g := f) (p := atTop) hUo ?_
      ((hunif z₀).mono (inter_subset_inter_left _ subset_closure)).tendstoLocallyUniformlyOn z₀
      ⟨hz₀, mem_ball_self one_pos⟩
    filter_upwards [hlarge (‖z₀ - a‖ + 1)] with n hn x hx
    refine hf n x ⟨hx.1, mem_ball_iff_norm.2 (lt_of_le_of_lt ?_ hn)⟩
    have h1 := norm_sub_le_norm_sub_add_norm_sub x z₀ a
    have h2 := mem_ball_iff_norm.1 hx.2
    linarith
  have hcont : ContinuousOn F (closure (region P ε)) := by
    intro z₀ hz₀
    have hev : ∀ᶠ n in atTop, ContinuousOn (f n) (closure (region P ε) ∩ ball z₀ 1) := by
      filter_upwards [hlarge (‖z₀ - a‖ + 1)] with n hn
      refine (hfc n).mono fun x hx ↦ hmem n x hx.1 (lt_of_le_of_lt ?_ hn)
      have h1 := norm_sub_le_norm_sub_add_norm_sub x z₀ a
      have h2 := mem_ball_iff_norm.1 hx.2
      linarith
    have h := (hunif z₀).continuousOn hev.frequently z₀ ⟨hz₀, mem_ball_self one_pos⟩
    exact (continuousWithinAt_inter (ball_mem_nhds z₀ one_pos)).1 h
  refine ⟨F, hharm, hcont, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hzc := frontier_subset_closure hz
    refine tendsto_nhds_unique (hlim z hzc) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hlarge ‖z - a‖] with n hn
    have h1 : z ∈ frontier (region P ε ∩ ball a (R n)) := by
      rw [(hΩ.inter isOpen_ball).frontier_eq]
      rw [hΩ.frontier_eq] at hz
      exact ⟨hmem n z hzc hn, fun h ↦ hz.2 h.1⟩
    rw [hfG n h1, hGg hz]
  · refine le_of_tendsto (hlim z (subset_closure hz)).abs ?_
    filter_upwards [hlarge ‖z - a‖] with n hn
    exact hfb n z (hmem n z (subset_closure hz) hn)

/-- The problem (2.1) has a solution if there is a bounded function with Laplacian `1`. -/
theorem LocFinite.exists_isVoltage (hP : LocFinite P) (hne : P.Nonempty) (hε : 0 < ε)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 2 v (region P ε)) (hΔ : ∀ z ∈ region P ε, Δ v z = 1)
    (hc : ContinuousOn v (closure (region P ε)))
    (hb : ∃ C : ℝ, ∀ z ∈ closure (region P ε), |v z| ≤ C) : ∃ u, IsVoltage P ε u := by
  have hΩ := hP.isOpen_region ε
  obtain ⟨C, hC⟩ := hb
  obtain ⟨f, hf, hfc, hfg, hfb⟩ := hP.exists_harmonicOnNhd hne hε (g := fun z ↦ -v z) (C := C)
    (hc.mono frontier_subset_closure).neg
    (fun z hz ↦ by rw [abs_neg]; exact hC z (frontier_subset_closure hz))
  refine ⟨fun z ↦ v z + f z, hv.add fun z hz ↦ (hf z hz).1.contDiffWithinAt, fun z hz ↦ ?_,
    hc.add hfc, fun z hz ↦ by simp [hfg hz], ⟨C + C, fun z hz ↦ ?_⟩⟩
  · have h : Δ (v + f) z = Δ v z + Δ f z :=
      (hv.contDiffAt (hΩ.mem_nhds hz)).laplacian_add (hf z hz).1
    change Δ (v + f) z = 1
    rw [h, hΔ z hz, (hf z hz).2.self_of_nhds, Pi.zero_apply, add_zero]
  · exact (abs_add_le _ _).trans (add_le_add (hC z (subset_closure hz)) (hfb z hz))

end VoltageDrop
