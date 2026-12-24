/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Sigma.Local
public import VoltageDrop.Dirichlet.Existence
public import VoltageDrop.Location.Center
import VoltageDrop.Hexagon.Lattice

/-!
# Theorem 1, and the maximum voltage drop in terms of the solution

The solution of (4.27) exists and is compared, by the maximum principle for bounded functions, with
`h(z) + (2π)⁻¹ log ε - ε² / 4`, where `h` is the function of Lemma 2: the error on the circles
around the pads is estimated by Lemma 3. With the location of the maximum voltage drop (Section 6)
this gives Theorem 2 up to the values of `h` at the centres, and a sharper estimate for the square
arrangement. The file also contains the scaling law of Section 2.

Deviation from the paper: "the solution" is the bounded solution. See `blueprint/G_theorems.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d ε : ℝ} {α : ℂ} {u : ℂ → ℝ}

/-- A point of the closure of the domain between the pads is not the centre of a pad. -/
theorem notMem_of_mem_closure_region {P : Set ℂ} (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ closure (region P ε)) : z ∉ P := by
  intro hmem
  have h0 := le_norm_sub_of_mem_closure hz z hmem
  rw [sub_self, norm_zero] at h0
  exact absurd h0 (not_le.2 hε)

/-- Comparison of the solution with a bounded function `v` with `Δv = 1`, shifted by a constant `c`:
a bound for `|v + c|` on the boundary of the pads bounds `|u - (v + c)|` everywhere. -/
theorem IsVoltage.abs_sub_add_const_le {P : Set ℂ} (hu : IsVoltage P ε u) (hP : LocFinite P)
    (hne : P.Nonempty) (hε : 0 < ε) {v : ℂ → ℝ}
    (hv : ∀ z ∈ closure (region P ε), ContDiffAt ℝ 2 v z) (hΔ : ∀ z ∈ region P ε, Δ v z = 1)
    (hb : ∃ C : ℝ, ∀ z ∈ region P ε, |v z| ≤ C) (c : ℝ) {M : ℝ}
    (hfr : ∀ z ∈ frontier (region P ε), |v z + c| ≤ M) :
    ∀ z ∈ closure (region P ε), |u z - (v z + c)| ≤ M := by
  have hC2 : ∀ z ∈ closure (region P ε), ContDiffAt ℝ 2 (fun x ↦ v x + c) z :=
    fun z hz ↦ (hv z hz).add contDiffAt_const
  refine hu.abs_sub_le hP hne hε (v := fun x ↦ v x + c)
    (fun z hz ↦ (hC2 z (subset_closure hz)).contDiffWithinAt) (fun z hz ↦ ?_)
    (fun z hz ↦ (hC2 z hz).continuousAt.continuousWithinAt) ?_ hfr
  · rw [show (fun x ↦ v x + c) = v + fun _ ↦ c from rfl,
      (hv z (subset_closure hz)).laplacian_add contDiffAt_const, hΔ z hz]
    simp [InnerProductSpace.laplacian_const]
  · obtain ⟨C, hC⟩ := hb
    exact ⟨C + |c|, fun z hz ↦ (abs_add_le _ _).trans (add_le_add_left (hC z hz) _)⟩

/-- The problem (4.27) has a solution. -/
theorem IsParam.exists_isVoltage (h : IsParam q d α) (hε : 0 < ε) :
    ∃ u, IsVoltage (lattice d α) ε u := by
  have hnot : ∀ z ∈ closure (region (lattice d α) ε), z ∉ lattice d α :=
    fun _ hz ↦ notMem_of_mem_closure_region hε hz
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
    have hd : triSide ≤ 3 / 2 := by
      have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
      have h : triSide ^ 2 ≤ 2 := by
        rw [triSide_sq]
        exact div_le_self (by norm_num) h3
      nlinarith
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
  have hnot : ∀ w ∈ closure (region Λ ε), w ∉ Λ :=
    fun _ hw ↦ notMem_of_mem_closure_region hε hw
  have hbdd : ∃ C : ℝ, ∀ w ∈ region Λ ε, |potential Λ w| ≤ C := by
    obtain ⟨C, hC⟩ := h.exists_abs_potential_le hε
    exact ⟨C, fun w hw ↦ hC w (le_norm_sub_of_mem_closure (subset_closure hw))⟩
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
  have key := hu.abs_sub_add_const_le h.locFinite ⟨0, zero_mem_lattice⟩ hε
    (v := potential Λ) (fun w hw ↦ h.contDiffAt_potential (hnot w hw))
    (fun w hw ↦ h.laplacian_potential (hnot w (subset_closure hw))) hbdd c hfr z
    (subset_closure hz)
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

/-- A point is between the pads of the rescaled arrangement exactly when the point divided by the
factor is between the original pads. -/
theorem mem_region_image_mul_iff {P : Set ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ} :
    w ∈ region ((fun z ↦ r * z) '' P) (r * ε) ↔ w / r ∈ region P ε := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  simp only [mem_region_iff, forall_mem_image]
  refine forall₂_congr fun a _ ↦ ?_
  have h : w - r * a = r * (w / r - a) := by field_simp
  rw [h, norm_mul, norm_real, Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]

/-- Scaling of the maximum voltage drop: the factor `r` for the lengths gives the factor `r²`. -/
theorem maxDrop_image_mul (P : Set ℂ) (ε : ℝ) {r : ℝ} (hr : 0 < r) :
    maxDrop ((fun z ↦ r * z) '' P) (r * ε) = r ^ 2 * maxDrop P ε := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hP : (fun z : ℂ ↦ (r⁻¹ : ℝ) * z) '' ((fun z ↦ r * z) '' P) = P := by
    rw [image_image]
    simp [hr0]
  have hε : r⁻¹ * (r * ε) = ε := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hset : {v | ∃ u, IsVoltage ((fun z ↦ r * z) '' P) (r * ε) u ∧
        ∃ z ∈ region ((fun z ↦ r * z) '' P) (r * ε), v = -u z} =
      r ^ 2 • {v | ∃ u, IsVoltage P ε u ∧ ∃ z ∈ region P ε, v = -u z} := by
    ext v
    rw [mem_smul_set]
    constructor
    · rintro ⟨u, hu, z, hz, rfl⟩
      have hu' := hu.scale (inv_pos.2 hr)
      rw [hP, hε] at hu'
      refine ⟨-(r⁻¹ ^ 2 * u z), ⟨_, hu', z / r, (mem_region_image_mul_iff hr).1 hz, ?_⟩, ?_⟩
      · rw [ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ z hr0]
      · rw [smul_eq_mul]
        field_simp
    · rintro ⟨_, ⟨u, hu, z, hz, rfl⟩, rfl⟩
      have hzr : (r : ℂ) * z / r = z := mul_div_cancel_left₀ z hr0
      refine ⟨_, hu.scale hr, r * z, (mem_region_image_mul_iff hr).2 (by rwa [hzr]), ?_⟩
      rw [hzr, smul_eq_mul, mul_neg]
  rw [maxDrop, hset, Real.sSup_smul_of_nonneg (sq_nonneg r), smul_eq_mul, maxDrop]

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
