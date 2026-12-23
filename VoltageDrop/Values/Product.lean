/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Lattice.Pair
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Liouville

/-!
# Two classical identities for the `σ`-function

The product formula for `σ(u + v) σ(u - v)`, by Liouville's theorem applied to the difference of
`σ(u + v) σ(u - v) / (σ(u)² σ(v)²)` and `℘(v) - ℘(u)`, and the duplication formula as its limit
`v → u`, for any lattice. Both are also in Tau Ceti (`Elliptic/Weierstrass/Addition`), in a file
with a long chain of imports that is not among the built modules of the package. See
`blueprint/E_values.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate
open scoped PeriodPair

@[expose] public noncomputable section

namespace VoltageDrop

/-- The difference of the two sides of the product formula, divided by `σ(u)² σ(v)²`. -/
private def productDefect (L : PeriodPair) (v u : ℂ) : ℂ :=
  L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v) /
    (L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2) + ℘[L] u - ℘[L] v

/-- The quotient of `σ`-functions in `productDefect` is periodic. -/
private theorem productDefect_periodic (L : PeriodPair) (v : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    Function.Periodic (productDefect L v) l := by
  intro u
  have hP : ℘[L] (u + l) = ℘[L] u := L.periodic_weierstrassP ⟨l, hl⟩ u
  unfold productDefect
  rw [hP]
  congr 2
  by_cases hu : u ∈ L.lattice
  · rw [L.weierstrassSigma_eq_zero_iff.2 hu,
      L.weierstrassSigma_eq_zero_iff.2 (add_mem hu hl)]
    simp
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.1 hl
  have h (w : ℂ) := L.weierstrassSigma_add_coe w ⟨l, hl⟩ (a := a) (b := b) hab
  simp only at h
  rw [show u + l + v = u + v + l by ring, show u + l - v = u - v + l by ring, h, h, h]
  set s : ℂ := (-1) ^ (a + b + a * b)
  have hs : s ≠ 0 := zpow_ne_zero _ (by norm_num)
  have he : cexp (L.quasiPeriod ⟨l, hl⟩ * (u + v + l / 2)) *
      cexp (L.quasiPeriod ⟨l, hl⟩ * (u - v + l / 2)) =
      cexp (L.quasiPeriod ⟨l, hl⟩ * (u + l / 2)) ^ 2 := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  set e := cexp (L.quasiPeriod ⟨l, hl⟩ * (u + l / 2))
  have he0 : e ≠ 0 := exp_ne_zero _
  rw [show ∀ a b c d : ℂ, s * a * c * (s * b * d) = s ^ 2 * (a * b) * (c * d) by intros; ring,
    he, show (s * e * L.weierstrassSigma u) ^ 2 * L.weierstrassSigma v ^ 2 =
      s ^ 2 * e ^ 2 * (L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hs)
      (pow_ne_zero _ he0))]

/-- The function `productDefect` is meromorphic. -/
private theorem productDefect_meromorphic (L : PeriodPair) (v : ℂ) :
    Meromorphic (productDefect L v) := by
  intro x
  have hσ (a : ℂ) : MeromorphicAt (fun u ↦ L.weierstrassSigma (u + a)) x := by
    simpa using (L.analyticAt_weierstrassSigma_mul_add 1 a x).meromorphicAt
  have h0 : MeromorphicAt L.weierstrassSigma x :=
    (L.differentiable_weierstrassSigma.analyticAt x).meromorphicAt
  exact ((((hσ v).mul (by simpa only [sub_eq_add_neg] using hσ (-v))).div
    ((h0.pow 2).mul (MeromorphicAt.const _ x))).add (L.meromorphic_weierstrassP x)).sub
    (MeromorphicAt.const _ x)

/-- The function `productDefect` has no pole at the origin. -/
private theorem productDefect_order_zero (L : PeriodPair) {v : ℂ} (hv : v ∉ L.lattice) :
    0 ≤ meromorphicOrderAt (productDefect L v) 0 := by
  set σ := L.weierstrassSigma with hσ
  have hσd : Differentiable ℂ σ := L.differentiable_weierstrassSigma
  set s : ℂ → ℂ := dslope σ 0 with hs
  have hsd : Differentiable ℂ s := fun z ↦
    ((Complex.differentiableOn_dslope (s := univ) univ_mem).2
      hσd.differentiableOn).differentiableAt univ_mem
  have hs0 : s 0 = 1 := by rw [hs, dslope_same, hσ, L.deriv_weierstrassSigma_zero]
  have hmul (z : ℂ) : σ z = z * s z := by
    have := sub_smul_dslope σ 0 z
    simpa [hσ, hs] using this.symm
  have hseven : Function.Even s := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [neg_zero]
    have h := hmul (-z)
    rw [hσ, L.weierstrassSigma_neg, ← hσ, hmul z, neg_mul, neg_inj] at h
    exact (mul_left_cancel₀ hz h).symm
  have hσv : σ v ≠ 0 := L.weierstrassSigma_ne_zero hv
  set F : ℂ → ℂ := fun u ↦ σ (u + v) * σ (u - v) / (σ v ^ 2 * s u ^ 2) + 1 with hF
  have hFeven : Function.Even F := by
    intro u
    have h1 : σ (-u + v) = -σ (u - v) := by
      rw [show -u + v = -(u - v) by ring, hσ, L.weierstrassSigma_neg]
    have h2 : σ (-u - v) = -σ (u + v) := by
      rw [show -u - v = -(u + v) by ring, hσ, L.weierstrassSigma_neg]
    simp only [hF, h1, h2, hseven u, neg_mul_neg, mul_comm (σ (u - v))]
  have hFa : AnalyticAt ℂ F 0 := by
    have ha : Differentiable ℂ fun u ↦ σ (u + v) * σ (u - v) :=
      (hσd.comp (by fun_prop)).mul (hσd.comp (by fun_prop))
    exact ((ha.analyticAt 0).div (analyticAt_const.mul ((hsd.analyticAt 0).pow 2))
      (by simp [hs0, hσv])).add analyticAt_const
  have hF0 : F 0 = 0 := by
    have : σ (-v) = -σ v := by rw [hσ, L.weierstrassSigma_neg]
    simp only [hF, zero_add, zero_sub, this, hs0]
    field_simp
    ring
  have hF1 : deriv F 0 = 0 := by
    have h := deriv_comp_neg (f := F) (x := 0)
    rw [show (fun x ↦ F (-x)) = F from funext hFeven, neg_zero] at h
    linear_combination h / 2
  have h2 : (2 : ℕ) ≤ analyticOrderAt F 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hFa]
    intro i hi
    interval_cases i <;> simpa [iteratedDeriv_one]
  obtain ⟨H, hH, hFH⟩ := (natCast_le_analyticOrderAt hFa).1 h2
  have hGa : AnalyticAt ℂ (fun u ↦ H u + L.weierstrassPExcept 0 u - ℘[L] v) 0 :=
    (hH.add (L.analyticAt_weierstrassPExcept 0)).sub analyticAt_const
  have heq : productDefect L v =ᶠ[𝓝[≠] 0] fun u ↦ H u + L.weierstrassPExcept 0 u - ℘[L] v := by
    have hne : ∀ᶠ u in 𝓝 (0 : ℂ), s u ≠ 0 :=
      hsd.continuous.continuousAt.eventually_ne (by simp [hs0])
    filter_upwards [hFH.filter_mono nhdsWithin_le_nhds, hne.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hsu (hu0 : u ≠ 0)
    have hP : ℘[L] u = L.weierstrassPExcept 0 u + 1 / u ^ 2 := by
      have := L.weierstrassPExcept_add (0 : L.lattice) u
      simpa using this.symm
    have hQ : σ (u + v) * σ (u - v) / (σ u ^ 2 * σ v ^ 2) = (F u - 1) / u ^ 2 := by
      simp only [hF, hmul u]
      field_simp
      ring
    unfold productDefect
    rw [← hσ, hQ, hP, hu, sub_zero, smul_eq_mul]
    field_simp
    ring
  rw [meromorphicOrderAt_congr heq]
  exact hGa.meromorphicOrderAt_nonneg

/-- The function `productDefect` is analytic outside the lattice. -/
private theorem productDefect_analyticAt (L : PeriodPair) {v x : ℂ} (hv : v ∉ L.lattice)
    (hx : x ∉ L.lattice) : AnalyticAt ℂ (productDefect L v) x := by
  have hσd : Differentiable ℂ L.weierstrassSigma := L.differentiable_weierstrassSigma
  have ha : Differentiable ℂ fun u ↦ L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v) :=
    (hσd.comp (by fun_prop)).mul (hσd.comp (by fun_prop))
  have h0 : L.weierstrassSigma x ^ 2 * L.weierstrassSigma v ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (L.weierstrassSigma_ne_zero hx))
      (pow_ne_zero _ (L.weierstrassSigma_ne_zero hv))
  exact (((ha.analyticAt x).div (((hσd.analyticAt x).pow 2).mul analyticAt_const) h0).add
    (L.analyticOnNhd_weierstrassP x hx)).sub analyticAt_const

/-- The function `productDefect` vanishes outside the lattice. -/
private theorem productDefect_eq_zero (L : PeriodPair) {u v : ℂ} (hu : u ∉ L.lattice)
    (hv : v ∉ L.lattice) : productDefect L v u = 0 := by
  have hell : L.IsEllipticFunction (productDefect L v) :=
    ⟨productDefect_meromorphic L v, fun _ hl ↦ productDefect_periodic L v hl⟩
  have hord (z : ℂ) : 0 ≤ meromorphicOrderAt (productDefect L v) z := by
    by_cases hz : z ∈ L.lattice
    · have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := productDefect L v)
        (g := fun w ↦ w + z) (x := 0) (by fun_prop) (by simp)
      rw [show productDefect L v ∘ (fun w ↦ w + z) = productDefect L v from
        funext (productDefect_periodic L v hz), zero_add] at h
      exact h ▸ productDefect_order_zero L hv
    · exact (productDefect_analyticAt L hv hz).meromorphicOrderAt_nonneg
  obtain ⟨c, hc⟩ := hell.exists_eventuallyEq_const hord
  have key {x : ℂ} (hx : x ∉ L.lattice) : productDefect L v x = c := by
    have h1 : productDefect L v =ᶠ[𝓝[≠] x] fun _ ↦ c := hc.filter_mono (by
      rw [Filter.codiscrete, Filter.codiscreteWithin]
      exact le_iSup₂_of_le x (mem_univ x) (by rw [compl_eq_univ_sdiff]))
    exact tendsto_nhds_unique
      ((productDefect_analyticAt L hv hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' h1.symm)
  rw [key hu, ← key hv]
  simp [productDefect]

/-- **Product formula**: `σ(u + v) σ(u - v) = (℘(v) - ℘(u)) σ(u)² σ(v)²`. -/
theorem sigma_add_mul_sigma_sub (L : PeriodPair) {u v : ℂ} (hu : u ∉ L.lattice)
    (hv : v ∉ L.lattice) :
    L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v) =
      (℘[L] v - ℘[L] u) * L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2 := by
  have h := productDefect_eq_zero L hu hv
  have h0 : L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (L.weierstrassSigma_ne_zero hu))
      (pow_ne_zero _ (L.weierstrassSigma_ne_zero hv))
  rw [productDefect, sub_eq_zero, ← eq_sub_iff_add_eq, div_eq_iff h0] at h
  rw [h, mul_assoc]

/-- **Duplication formula**: `σ(2z) = -℘'(z) σ(z)⁴`. -/
theorem sigma_two_mul (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassSigma (2 * z) = -℘'[L] z * L.weierstrassSigma z ^ 4 := by
  set σ := L.weierstrassSigma with hσ
  have hσc : Continuous σ := L.continuous_weierstrassSigma
  have hP : HasDerivAt ℘[L] (℘'[L] z) z := by
    have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have hPs : Tendsto (fun t ↦ t⁻¹ * (℘[L] (z + t) - ℘[L] z)) (𝓝[≠] 0) (𝓝 (℘'[L] z)) := by
    simpa only [smul_eq_mul] using hP.tendsto_slope_zero
  have hσs : Tendsto (fun t ↦ t⁻¹ * σ t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [hσ] using L.hasDerivAt_weierstrassSigma_zero.tendsto_slope_zero
  have hcont (f : ℂ → ℂ) (hf : Continuous f) : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t ↦ σ (2 * z + t) * (t⁻¹ * σ t)) (𝓝[≠] 0) (𝓝 (σ (2 * z) * 1)) := by
    refine Tendsto.mul ?_ hσs
    simpa using hcont (fun t ↦ σ (2 * z + t)) (hσc.comp (by fun_prop))
  have hr : Tendsto (fun t ↦ -(t⁻¹ * (℘[L] (z + t) - ℘[L] z)) * σ (z + t) ^ 2 * σ z ^ 2)
      (𝓝[≠] 0) (𝓝 (-℘'[L] z * σ z ^ 2 * σ z ^ 2)) := by
    refine (hPs.neg.mul ?_).mul_const _
    simpa using hcont (fun t ↦ σ (z + t) ^ 2) ((hσc.comp (by fun_prop)).pow 2)
  have heq : (fun t ↦ σ (2 * z + t) * (t⁻¹ * σ t)) =ᶠ[𝓝[≠] 0]
      fun t ↦ -(t⁻¹ * (℘[L] (z + t) - ℘[L] z)) * σ (z + t) ^ 2 * σ z ^ 2 := by
    have hne : ∀ᶠ t in 𝓝 (0 : ℂ), z + t ∉ L.lattice := by
      have : ContinuousAt (fun t : ℂ ↦ z + t) 0 := by fun_prop
      exact this.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hz))
    filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with t ht
    have h := sigma_add_mul_sigma_sub L ht hz
    rw [show z + t + z = 2 * z + t by ring, add_sub_cancel_left, ← hσ] at h
    linear_combination t⁻¹ * h
  have := tendsto_nhds_unique (hl.congr' heq) hr
  linear_combination this

end VoltageDrop
