/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Sigma.Local
public import VoltageDrop.Dirichlet.Existence
public import VoltageDrop.Location.Center

/-!
# Theorem 1, and the maximum voltage drop in terms of the solution

See `blueprint/G_theorems.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d ε : ℝ} {α : ℂ} {u : ℂ → ℝ}

/-- The problem (4.27) has a solution. -/
theorem IsParam.exists_isVoltage (h : IsParam q d α) (hε : 0 < ε) :
    ∃ u, IsVoltage (lattice d α) ε u := by
  have hnot : ∀ z ∈ closure (region (lattice d α) ε), z ∉ lattice d α := by
    intro z hz hmem
    have h0 := le_norm_sub_of_mem_closure hz z hmem
    rw [sub_self, norm_zero] at h0
    exact absurd h0 (not_le.2 hε)
  obtain ⟨C, hC⟩ := h.exists_abs_potential_le hε
  exact h.locFinite.exists_isVoltage ⟨0, zero_mem_lattice⟩ hε
    (v := potential (lattice d α))
    (fun z hz ↦ (h.contDiffAt_potential (hnot z (subset_closure hz))).contDiffWithinAt)
    (fun z hz ↦ h.laplacian_potential (hnot z (subset_closure hz)))
    (fun z hz ↦ (h.contDiffAt_potential (hnot z hz)).continuousAt.continuousWithinAt)
    ⟨C, fun z hz ↦ hC z (le_norm_sub_of_mem_closure hz)⟩

/-- `ε < d / 2` implies the hypothesis `ε^q ≤ 3 / 5` of Lemma 3. -/
theorem IsParam.pow_le (h : IsParam q d α) (hε : 0 < ε) (hεd : ε < d / 2) :
    ε ^ q ≤ 3 / 5 := by
  cases h with
  | square =>
    calc ε ^ 4 ≤ (1 / 2) ^ 4 := by gcongr
      _ ≤ 3 / 5 := by norm_num
  | triangular =>
    have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    have hsq : triSide ^ 2 ≤ 2 := by
      have h4 : (3 ^ (1 / 4 : ℝ) : ℝ) ^ 2 = √3 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num)]
        norm_num
      rw [triSide, div_pow, Real.sq_sqrt (by norm_num), h4]
      exact div_le_self (by norm_num) h3
    have hd : triSide ≤ 3 / 2 := by nlinarith
    calc ε ^ 6 ≤ (3 / 4) ^ 6 := by gcongr; linarith
      _ ≤ 3 / 5 := by norm_num

/-- Theorem 1 with any bound for `|log |σ(w)| - log |w||` on the circle `|w| = ε`. -/
theorem IsVoltage.abs_sub_potential_le_of_forall (h : IsParam q d α)
    (hu : IsVoltage (lattice d α) ε u) (hε : 0 < ε) (hεd : ε < d) {M : ℝ}
    (hM : ∀ w : ℂ, ‖w‖ = ε → |Real.log ‖sigma (lattice d α) w‖ - Real.log ‖w‖| ≤ M) {z : ℂ}
    (hz : z ∈ region (lattice d α) ε) :
    |u z - (potential (lattice d α) z + 1 / (2 * π) * Real.log ε - ε ^ 2 / 4)| ≤ M / (2 * π) := by
  set Λ := lattice d α
  set c : ℝ := 1 / (2 * π) * Real.log ε - ε ^ 2 / 4 with hc
  have hnot : ∀ w ∈ closure (region Λ ε), w ∉ Λ := by
    intro w hw hmem
    have h0 := le_norm_sub_of_mem_closure hw w hmem
    rw [sub_self, norm_zero] at h0
    exact absurd h0 (not_le.2 hε)
  have hC2 : ∀ w ∈ closure (region Λ ε), ContDiffAt ℝ 2 (fun x ↦ potential Λ x + c) w :=
    fun w hw ↦ (h.contDiffAt_potential (hnot w hw)).add contDiffAt_const
  have hΔ : ∀ w ∈ region Λ ε, Δ (fun x ↦ potential Λ x + c) w = 1 := by
    intro w hw
    have hw' := hnot w (subset_closure hw)
    rw [show (fun x ↦ potential Λ x + c) = potential Λ + fun _ ↦ c from rfl,
      (h.contDiffAt_potential hw').laplacian_add contDiffAt_const,
      h.laplacian_potential hw']
    simp [InnerProductSpace.laplacian_const]
  have hbdd : ∃ C : ℝ, ∀ w ∈ region Λ ε, |potential Λ w + c| ≤ C := by
    obtain ⟨C, hC⟩ := h.exists_abs_potential_le hε
    refine ⟨C + |c|, fun w hw ↦ (abs_add_le _ _).trans ?_⟩
    gcongr
    exact hC w (le_norm_sub_of_mem_closure (subset_closure hw))
  have hfr : ∀ w ∈ frontier (region Λ ε), |potential Λ w + c| ≤ M / (2 * π) := by
    intro w hw
    obtain ⟨a, ha, hwa⟩ := h.locFinite.exists_norm_sub_eq hw
    have hmem : w - a ∉ Λ := by
      intro hm
      have h0 : w - a ≠ 0 := norm_pos_iff.1 (hwa ▸ hε)
      exact absurd (h.le_norm hm h0) (not_le.2 (hwa ▸ hεd))
    have hper : potential Λ w = potential Λ (w - a) := by
      conv_lhs => rw [← sub_add_cancel w a]
      exact h.potential_add hmem ha
    have hval : potential Λ (w - a) + c =
        -(1 / (2 * π)) * (Real.log ‖sigma Λ (w - a)‖ - Real.log ‖w - a‖) := by
      rw [potential, hc, hwa]; ring
    have hpi : (0 : ℝ) < 1 / (2 * π) := by positivity
    rw [hper, hval, abs_mul, abs_neg, abs_of_pos hpi, one_div_mul_eq_div]
    gcongr
    exact hM _ hwa
  have key := hu.abs_sub_le h.locFinite ⟨0, zero_mem_lattice⟩ hε
    (v := fun x ↦ potential Λ x + c)
    (fun w hw ↦ (hC2 w (subset_closure hw)).contDiffWithinAt) hΔ
    (fun w hw ↦ (hC2 w hw).continuousAt.continuousWithinAt) hbdd hfr z (subset_closure hz)
  rwa [hc, ← add_sub_assoc] at key

/-- **Theorem 1**, the estimate (4.29) of the function `h_ε` defined by (4.28). -/
theorem IsVoltage.abs_sub_potential_le (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεq : ε ^ q ≤ 3 / 5) {z : ℂ} (hz : z ∈ region (lattice d α) ε) :
    |u z - (potential (lattice d α) z + 1 / (2 * π) * Real.log ε - ε ^ 2 / 4)| ≤
      latticeConst q (lattice d α) / (2 * π) * (ε ^ q + ε ^ (2 * q)) := by
  have hε1 : ε < 1 :=
    (pow_lt_one_iff_of_nonneg hε.le (by linarith [h.four_le] : q ≠ 0)).1 (by linarith)
  refine (hu.abs_sub_potential_le_of_forall h hε (hε1.trans_le h.one_le)
    (M := latticeConst q (lattice d α) * (ε ^ q + ε ^ (2 * q))) (fun w hw ↦ ?_) hz).trans_eq
    (by ring)
  rw [← hw]
  exact h.abs_log_norm_sigma_sub_le (hw ▸ hεq)

/-- If the solution has a minimum at `b`, the maximum voltage drop is `-u(b)`. -/
theorem IsVoltage.maxDrop_eq {P : Set ℂ} (hu : IsVoltage P ε u) (hP : LocFinite P)
    (hne : P.Nonempty) (hε : 0 < ε) {b : ℂ} (hb : b ∈ region P ε)
    (hmin : ∀ z ∈ region P ε, u b ≤ u z) : maxDrop P ε = -u b := by
  refine IsGreatest.csSup_eq ⟨⟨u, hu, b, hb, rfl⟩, ?_⟩
  rintro v ⟨u', hu', z, hz, rfl⟩
  rw [hu'.eqOn hu hP hne hε (subset_closure hz)]
  exact neg_le_neg (hmin z hz)

/-- The voltage drop at a point is at most the maximum voltage drop. -/
theorem IsVoltage.neg_le_maxDrop {P : Set ℂ} (hu : IsVoltage P ε u) (hP : LocFinite P)
    (hne : P.Nonempty) (hε : 0 < ε) {b : ℂ} (hb : b ∈ region P ε) :
    -u b ≤ maxDrop P ε := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine le_csSup ⟨C, ?_⟩ ⟨u, hu, b, hb, rfl⟩
  rintro v ⟨u', hu', z, hz, rfl⟩
  rw [hu'.eqOn hu hP hne hε (subset_closure hz)]
  exact (neg_le_abs _).trans (hC z hz)

/-- The maximum voltage drop in the square and in the triangular arrangement, up to the error of
Theorem 1. -/
theorem IsParam.abs_maxDrop_sub_le (h : IsParam q d α) (hε : 0 < ε) (hεd : ε < d / 2) :
    |maxDrop (lattice d α) ε - (1 / (2 * π) * Real.log (1 / ε) -
        potential (lattice d α) (center q d) + ε ^ 2 / 4)| ≤
      latticeConst q (lattice d α) / (2 * π) * (ε ^ q + ε ^ (2 * q)) := by
  obtain ⟨u, hu⟩ := h.exists_isVoltage hε
  have hb := h.center_mem_region hεd
  rw [hu.maxDrop_eq h.locFinite ⟨0, zero_mem_lattice⟩ hε hb
    fun z hz ↦ hu.center_le h hε hεd hz]
  have := h.pos
  have key := hu.abs_sub_potential_le h hε (h.pow_le hε hεd) hb
  rw [abs_sub_comm] at key
  refine le_of_eq_of_le (congrArg abs ?_) key
  rw [one_div ε, Real.log_inv]
  ring

/-- A sharper estimate for the square arrangement, which is used in the comparison of the
arrangements for all the sizes of the pads. -/
theorem abs_maxDrop_square_sub_le_sharp (hε : 0 < ε) (hε' : ε < 1 / 2) :
    |maxDrop squareLattice ε - (1 / (2 * π) * Real.log (1 / ε) -
        potential squareLattice (center 4 1) + ε ^ 2 / 4)| ≤
      ((3 / 4 * ε ^ 4 + 1 / 4 * ε ^ 8) * (1 + (3 / 4 * ε ^ 4 + 1 / 4 * ε ^ 8)) +
        (latticeConst 4 squareLattice - 5 / 4) * (ε ^ 4 * (1 + ε ^ 4 / 16))) / (2 * π) := by
  have h := IsParam.square
  have hεd : ε < 1 / 2 := hε'
  obtain ⟨u, hu⟩ := h.exists_isVoltage hε
  have hb := h.center_mem_region hεd
  change |maxDrop (lattice ((1 : ℝ) : ℂ) I) ε - _| ≤ _
  rw [hu.maxDrop_eq h.locFinite ⟨0, zero_mem_lattice⟩ hε hb
    fun z hz ↦ hu.center_le h hε hεd hz]
  have key := hu.abs_sub_potential_le_of_forall h hε (by linarith)
    (M := (3 / 4 * ε ^ 4 + 1 / 4 * ε ^ 8) * (1 + (3 / 4 * ε ^ 4 + 1 / 4 * ε ^ 8)) +
      (latticeConst 4 squareLattice - 5 / 4) * (ε ^ 4 * (1 + ε ^ 4 / 16)))
    (fun w hw ↦ by
      rw [← hw]
      simpa only [squareLattice, ofReal_one] using
        abs_log_norm_sigma_square_sub_le (hw.le.trans hε'.le)) hb
  rw [abs_sub_comm] at key
  refine le_of_eq_of_le (congrArg abs ?_) key
  rw [one_div ε, Real.log_inv, squareLattice, ofReal_one]
  ring

end VoltageDrop
