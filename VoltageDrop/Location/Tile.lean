/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Maximum

/-!
# The fundamental triangle

The triangle with vertices `0`, `d / 2` and the centre `b` of a cell is a fundamental domain for the
group of symmetries of each of the two lattices. See `blueprint/D_location.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d ε : ℝ} {α : ℂ} {u : ℂ → ℝ}

/-- The closed triangle with vertices `0`, `d / 2` and the centre `b` of the cell. -/
def tile (q : ℕ) (d : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ Real.tan (π / q) * z.re ∧ z.re ≤ d / 2}

/-- The triangle is compact. -/
theorem IsParam.isCompact_tile (h : IsParam q d α) : IsCompact (tile q d) := by sorry

/-- The points of the lattice different from `0` are at distance at least `d / 2` from the
triangle, so the only pad that meets the triangle is the one with centre `0`. -/
theorem IsParam.half_le_norm_sub_of_mem_tile (h : IsParam q d α) {z l : ℂ}
    (hz : z ∈ tile q d) (hl : l ∈ lattice d α) (h0 : l ≠ 0) : d / 2 ≤ ‖z - l‖ := by sorry

/-- Every point `z` of the plane is equivalent to a point `z'` of the triangle under the group of
symmetries of the lattice. The equivalence is expressed by the condition that every invariant
function has the same value at `z` and `z'`. -/
theorem IsParam.exists_mem_tile (h : IsParam q d α) (z : ℂ) :
    ∃ z' ∈ tile q d, (∀ {β : Type} (f : ℂ → β), (∀ w, ∀ l ∈ lattice d α, f (w + l) = f w) →
      (∀ w, f (α * w) = f w) → (∀ w, f (conj w) = f w) → f z' = f z) ∧
      (z' = center q d →
        z - center q d ∈ lattice d α ∨ z + center q d ∈ lattice d α) := by sorry

/-- The pads of the two lattices are disjoint for `ε < d / 2`. -/
theorem IsParam.two_mul_lt_norm_sub (h : IsParam q d α) (hεd : ε < d / 2) :
    ∀ a ∈ lattice d α, ∀ b ∈ lattice d α, a ≠ b → 2 * ε < ‖a - b‖ := by sorry

/-- The solution is periodic. -/
theorem IsVoltage.add_lattice (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u) (hε : 0 < ε)
    {z l : ℂ} (hz : z ∈ region (lattice d α) ε) (hl : l ∈ lattice d α) :
    u (z + l) = u z := by sorry

/-- The solution is invariant under multiplication by `α`. -/
theorem IsVoltage.mul_param (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u) (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ region (lattice d α) ε) : u (α * z) = u z := by sorry

/-- The solution is invariant under conjugation. -/
theorem IsVoltage.conj_param (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u) (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ region (lattice d α) ε) : u (conj z) = u z := by sorry

end VoltageDrop
