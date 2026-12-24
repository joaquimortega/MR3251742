/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Lattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma

/-!
# Comparison with the elliptic functions of Mathlib and Tau Ceti

The set `lattice d α` is the lattice of a `PeriodPair`, and the functions `σ` and `ζ` of the paper
are the functions `PeriodPair.weierstrassSigma` and `PeriodPair.weierstrassZeta` of Tau Ceti. See
`blueprint/A_lattice.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {d α : ℂ}

/-- The pair of periods `d`, `α d`. -/
def pair (d α : ℂ) (hd : d ≠ 0) (hα : 0 < α.im) : PeriodPair where
  ω₁ := d
  ω₂ := α * d
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h ↦ ?_
    have h' : d * (s + t * α) = 0 := by
      rw [← h, Complex.real_smul, Complex.real_smul]
      ring
    have h'' := (mul_eq_zero.1 h').resolve_left hd
    have ht : t = 0 := by
      have him := congrArg Complex.im h''
      rw [add_im, ofReal_im, zero_add, im_ofReal_mul, zero_im] at him
      exact (mul_eq_zero.1 him).resolve_right hα.ne'
    rw [ht, ofReal_zero, zero_mul, add_zero, ofReal_eq_zero] at h''
    exact ⟨h'', ht⟩

/-- The lattice of the pair of periods is the lattice (4.2). -/
theorem coe_lattice_pair (hd : d ≠ 0) (hα : 0 < α.im) :
    ((pair d α hd hα).lattice : Set ℂ) = lattice d α := by
  ext z
  rw [SetLike.mem_coe, PeriodPair.mem_lattice]
  simp only [pair, lattice, Set.mem_ofPred_eq, eq_comm]

/-- The lattice (4.2) is closed. -/
theorem isClosed_lattice {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) : IsClosed (lattice d α) := by
  rw [← coe_lattice_pair hd hα]
  exact (pair d α hd hα).isClosed_lattice

/-- The sums `∑ |λ - a|^{-s}`, `s > 2`, over a lattice converge. -/
theorem summable_inv_norm_sub_pow (hd : d ≠ 0) (hα : 0 < α.im) (a : ℂ) {s : ℕ} (hs : 2 < s) :
    Summable fun l : lattice d α ↦ 1 / ‖(l : ℂ) - a‖ ^ s := by
  set L := pair d α hd hα
  have h := ZLattice.summable_norm_sub_inv_pow L.lattice s
    (by rw [L.finrank_lattice]; exact hs) a
  rw [← coe_lattice_pair hd hα]
  refine h.congr fun l ↦ ?_
  rw [inv_pow, one_div]

/-- The sum `∑ |λ|^{-s}`, `s > 2`, over the nonzero points of a lattice converges. -/
theorem summable_inv_norm_pow_diff_zero (hd : d ≠ 0) (hα : 0 < α.im) {s : ℕ} (hs : 2 < s) :
    Summable fun l : ↥(lattice d α \ {0}) ↦ 1 / ‖(l : ℂ)‖ ^ s := by
  refine ((summable_inv_norm_sub_pow hd hα 0 hs).comp_injective
    (Set.inclusion_injective (Set.sdiff_subset : lattice d α \ {0} ⊆ _))).congr fun l ↦ ?_
  simp only [Function.comp_apply, sub_zero]

/-- The function (4.4) is the `σ`-function of Tau Ceti. -/
theorem sigma_coe_lattice (L : PeriodPair) (z : ℂ) :
    sigma (L.lattice : Set ℂ) z = L.weierstrassSigma z := by
  set f : ℂ → ℂ := fun l ↦ (1 - z / l) * exp (z / l + z ^ 2 / (2 * l ^ 2)) with hf
  have h0 : f 0 = 1 := by simp [hf]
  have hfac : ∀ l : ℂ, weierstrassFactor 2 (z / l) = f l := by
    intro l
    rw [weierstrassFactor_eq_mul_exp_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf]
    congr 2
    push_cast
    ring
  have hind : ((L.lattice : Set ℂ) \ {0}).mulIndicator f =
      (L.lattice : Set ℂ).mulIndicator f := by
    have h1 : Function.mulSupport ((L.lattice : Set ℂ).mulIndicator f) ⊆ {0}ᶜ := by
      intro x hx hx0
      rw [Set.mem_singleton_iff] at hx0
      subst hx0
      exact hx (by rw [Set.mulIndicator_of_mem (zero_mem L.lattice), h0])
    rw [Set.sdiff_eq, Set.inter_comm, ← Set.mulIndicator_mulIndicator,
      Set.mulIndicator_eq_self.2 h1]
  have key : ∏' l : ↥((L.lattice : Set ℂ) \ {0}), f l = ∏' l : ↥(L.lattice : Set ℂ), f l := by
    rw [tprod_subtype ((L.lattice : Set ℂ) \ {0}) f, tprod_subtype (L.lattice : Set ℂ) f, hind]
  rw [PeriodPair.weierstrassSigma_def, sigma]
  refine congrArg (z * ·) (key.trans (tprod_congr fun l ↦ (hfac _).symm))

/-- The function (4.5) is the `ζ`-function of Tau Ceti. -/
theorem zeta_coe_lattice (L : PeriodPair) (z : ℂ) :
    zeta (L.lattice : Set ℂ) z = L.weierstrassZeta z := by
  classical
  set f : ℂ → ℂ := fun l ↦ 1 / (z - l) + 1 / l + z / l ^ 2 with hf
  have h0 : f 0 = 1 / z := by simp [hf]
  have hs : Summable fun l : L.lattice ↦ f l := (L.hasSum_weierstrassZeta z).summable
  have key : ∑' l : L.lattice, (if l = 0 then 0 else f l) =
      ∑' l : ↥((L.lattice : Set ℂ) \ {0}), f l := by
    have h1 : ∑' l : L.lattice, (if l = 0 then 0 else f l) =
        ∑' l : ↥(L.lattice : Set ℂ), (fun x : ℂ ↦ if x = 0 then 0 else f x) l :=
      tsum_congr fun l ↦ by simp
    have hind : (L.lattice : Set ℂ).indicator (fun x : ℂ ↦ if x = 0 then 0 else f x) =
        ((L.lattice : Set ℂ) \ {0}).indicator f := by
      have e : (fun x : ℂ ↦ if x = 0 then 0 else f x) = ({0}ᶜ : Set ℂ).indicator f := by
        funext x
        by_cases hx : x = 0 <;> simp [hx]
      rw [e, Set.indicator_indicator, Set.sdiff_eq]
    rw [h1, tsum_subtype (L.lattice : Set ℂ) (fun x : ℂ ↦ if x = 0 then 0 else f x),
      tsum_subtype ((L.lattice : Set ℂ) \ {0}) f, hind]
  rw [zeta, ← (L.hasSum_weierstrassZeta z).tsum_eq]
  change _ = ∑' l : L.lattice, f l
  rw [hs.tsum_eq_add_tsum_ite 0, key]
  simp only [ZeroMemClass.coe_zero, h0]
  rfl

end VoltageDrop
