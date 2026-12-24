/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Lattice.Basic

/-!
# The domain between the pads

Topology of `region P ε` for a locally finite set `P` of centres. See `blueprint/C_dirichlet.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {P : Set ℂ} {ε : ℝ}

/-- `P` has finitely many points in every disc. -/
def LocFinite (P : Set ℂ) : Prop := ∀ R : ℝ, (P ∩ closedBall 0 R).Finite

/-- A point is between the pads if its distance to every centre is larger than `ε`. -/
theorem mem_region_iff {z : ℂ} : z ∈ region P ε ↔ ∀ a ∈ P, ε < ‖z - a‖ := by
  simp [region, mem_closedBall, dist_eq_norm, not_le]

/-- The domain is open. -/
theorem LocFinite.isOpen_region (hP : LocFinite P) (ε : ℝ) : IsOpen (region P ε) := by
  have hf : LocallyFinite fun a : P ↦ closedBall (a : ℂ) ε := by
    intro z
    refine ⟨ball z 1, ball_mem_nhds z one_pos, ?_⟩
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (hP (‖z‖ + 1 + ε)).subset ?_
    rintro _ ⟨a, ⟨w, hwa, hwz⟩, rfl⟩
    refine ⟨a.property, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    rw [mem_closedBall] at hwa
    rw [mem_ball] at hwz
    have h1 := dist_triangle (a : ℂ) w 0
    have h2 := dist_triangle w z 0
    rw [dist_comm] at hwa
    simp only [dist_zero_right] at h1 h2
    linarith
  have h := hf.isClosed_iUnion fun _ ↦ isClosed_closedBall
  rw [region, isOpen_compl_iff, biUnion_eq_iUnion]
  exact h

/-- Points of the closure of the domain are at distance at least `ε` from the centres. -/
theorem le_norm_sub_of_mem_closure {z : ℂ} (hz : z ∈ closure (region P ε)) :
    ∀ a ∈ P, ε ≤ ‖z - a‖ := by
  intro a ha
  have h : closure (region P ε) ⊆ {w | ε ≤ ‖w - a‖} :=
    closure_minimal (fun w hw ↦ (mem_region_iff.1 hw a ha).le)
      (isClosed_le continuous_const (by fun_prop))
  exact h hz

/-- A boundary point of the domain is on the boundary of a pad. -/
theorem LocFinite.exists_norm_sub_eq (hP : LocFinite P) {z : ℂ} (hz : z ∈ frontier (region P ε)) :
    ∃ a ∈ P, ‖z - a‖ = ε := by
  rw [(hP.isOpen_region ε).frontier_eq] at hz
  obtain ⟨hcl, hnot⟩ := hz
  rw [mem_region_iff] at hnot
  push Not at hnot
  obtain ⟨a, ha, hle⟩ := hnot
  exact ⟨a, ha, le_antisymm hle (le_norm_sub_of_mem_closure hcl a ha)⟩

/-- Removing centres keeps a set of centres locally finite. -/
theorem LocFinite.sdiff (hP : LocFinite P) (Q : Set ℂ) : LocFinite (P \ Q) :=
  fun R ↦ (hP R).subset (inter_subset_inter_left _ sdiff_subset)

/-- A point which is outside the pad with centre `a` and outside the other pads is between the
pads. -/
theorem mem_region_of_mem_region_sdiff {a z : ℂ} (hz : z ∈ region (P \ {a}) ε)
    (hza : ε < ‖z - a‖) : z ∈ region P ε := by
  refine mem_region_iff.2 fun b hb ↦ ?_
  by_cases hba : b = a
  · rwa [hba]
  · exact mem_region_iff.1 hz b ⟨hb, hba⟩

/-- If the pads are disjoint, a point of the pad with centre `a` is outside the other pads. -/
theorem mem_region_sdiff_singleton {a z : ℂ}
    (hsep : ∀ b ∈ P, a ≠ b → 2 * ε < ‖a - b‖) (hza : ‖z - a‖ ≤ ε) :
    z ∈ region (P \ {a}) ε := by
  refine mem_region_iff.2 ?_
  rintro b ⟨hb, hba⟩
  have h1 := hsep b hb (Ne.symm hba)
  have h2 : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
    rw [norm_sub_rev z a]; exact norm_sub_le_norm_sub_add_norm_sub a z b
  linarith

/-- The points `a + (1 + t) (z - a)` of the ray from `a` through `z` tend to `z` as `t → 0⁺`. -/
theorem tendsto_add_one_add_mul_sub (a z : ℂ) :
    Tendsto (fun t : ℝ ↦ a + (1 + t : ℝ) * (z - a)) (𝓝[>] 0) (𝓝 z) := by
  have h : Continuous fun t : ℝ ↦ a + (1 + t : ℝ) * (z - a) := by fun_prop
  exact (h.tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds

/-- Let `z` be on the circle of the pad with centre `a` and outside the other pads. The points of
the ray from `a` through `z` which are slightly beyond `z` are between the pads. -/
theorem LocFinite.eventually_mem_region_of_norm_sub_eq (hP : LocFinite P) (hε : 0 < ε) {a z : ℂ}
    (hz : z ∈ region (P \ {a}) ε) (hza : ‖z - a‖ = ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + (1 + t : ℝ) * (z - a) ∈ region P ε := by
  filter_upwards [(tendsto_add_one_add_mul_sub a z).eventually
    (((hP.sdiff {a}).isOpen_region ε).mem_nhds hz), self_mem_nhdsWithin] with t ht (htpos : 0 < t)
  refine mem_region_of_mem_region_sdiff ht ?_
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hza]
  exact lt_mul_of_one_lt_left hε (by linarith)

/-- If the pads are disjoint, the points at distance at least `ε` from the centres are in the
closure of the domain. -/
theorem LocFinite.mem_closure_region (hP : LocFinite P) (hε : 0 < ε)
    (hsep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 2 * ε < ‖a - b‖) {z : ℂ} (hz : ∀ a ∈ P, ε ≤ ‖z - a‖) :
    z ∈ closure (region P ε) := by
  by_cases h : z ∈ region P ε
  · exact subset_closure h
  rw [mem_region_iff] at h
  push Not at h
  obtain ⟨a, ha, hle⟩ := h
  exact mem_closure_of_tendsto (tendsto_add_one_add_mul_sub a z)
    (hP.eventually_mem_region_of_norm_sub_eq hε (mem_region_sdiff_singleton (hsep a ha) hle)
      (le_antisymm hle (hz a ha)))

/-- An isometry `z ↦ T z + c` which preserves the set of centres preserves the domain. -/
theorem mem_region_isometry_iff (T : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (hT : ∀ z, T z + c ∈ P ↔ z ∈ P) {z : ℂ} :
    T z + c ∈ region P ε ↔ z ∈ region P ε := by
  have key : ∀ a : ℂ, ‖T z + c - (T a + c)‖ = ‖z - a‖ := fun a ↦ by
    rw [add_sub_add_right_eq_sub, ← map_sub, T.norm_map]
  simp only [mem_region_iff]
  constructor
  · intro h a ha
    rw [← key]
    exact h _ ((hT a).2 ha)
  · intro h b hb
    have hb' : T (T.symm (b - c)) + c = b := by simp
    have := h (T.symm (b - c)) ((hT _).1 (hb'.symm ▸ hb))
    rwa [← key, hb'] at this

/-- A point is between the pads of the rescaled arrangement exactly when the point divided by the
factor is between the original pads. -/
theorem mem_region_image_mul_iff {P : Set ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ} :
    w ∈ region ((fun z ↦ r * z) '' P) (r * ε) ↔ w / r ∈ region P ε := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  simp only [mem_region_iff, forall_mem_image]
  refine forall₂_congr fun a _ ↦ ?_
  have h : w - r * a = r * (w / r - a) := by field_simp
  rw [h, norm_mul, norm_real, Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]

/-- The two lattices are locally finite. -/
theorem IsParam.locFinite {q : ℕ} {d : ℝ} {α : ℂ} (h : IsParam q d α) :
    LocFinite (lattice d α) :=
  h.finite_inter_closedBall

end VoltageDrop
