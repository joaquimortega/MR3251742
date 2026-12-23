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
theorem mem_region_iff {z : ℂ} : z ∈ region P ε ↔ ∀ a ∈ P, ε < ‖z - a‖ := by sorry

/-- The domain is open. -/
theorem LocFinite.isOpen_region (hP : LocFinite P) (ε : ℝ) : IsOpen (region P ε) := by sorry

/-- Points of the closure of the domain are at distance at least `ε` from the centres. -/
theorem le_norm_sub_of_mem_closure {z : ℂ} (hz : z ∈ closure (region P ε)) :
    ∀ a ∈ P, ε ≤ ‖z - a‖ := by sorry

/-- A boundary point of the domain is on the boundary of a pad. -/
theorem LocFinite.exists_norm_sub_eq (hP : LocFinite P) {z : ℂ} (hz : z ∈ frontier (region P ε)) :
    ∃ a ∈ P, ‖z - a‖ = ε := by sorry

/-- If the pads are disjoint, the points at distance at least `ε` from the centres are in the
closure of the domain. -/
theorem LocFinite.mem_closure_region (hP : LocFinite P) (hε : 0 < ε)
    (hsep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 2 * ε < ‖a - b‖) {z : ℂ} (hz : ∀ a ∈ P, ε ≤ ‖z - a‖) :
    z ∈ closure (region P ε) := by sorry

/-- An isometry `z ↦ T z + c` which preserves the set of centres preserves the domain. -/
theorem mem_region_isometry_iff (T : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (hT : ∀ z, T z + c ∈ P ↔ z ∈ P) {z : ℂ} :
    T z + c ∈ region P ε ↔ z ∈ region P ε := by sorry

/-- The two lattices are locally finite. -/
theorem IsParam.locFinite {q : ℕ} {d : ℝ} {α : ℂ} (h : IsParam q d α) :
    LocFinite (lattice d α) := by sorry

end VoltageDrop
