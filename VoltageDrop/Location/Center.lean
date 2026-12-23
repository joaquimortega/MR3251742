/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Location.Square
public import VoltageDrop.Location.Triangle

/-!
# The maximum voltage drop occurs at the centres of the cells

End of Section 6. See `blueprint/D_location.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d ε : ℝ} {α : ℂ} {u : ℂ → ℝ}

/-- The centre of the cell is between the pads. -/
theorem IsParam.center_mem_region (h : IsParam q d α) (hεd : ε < d / 2) :
    center q d ∈ region (lattice d α) ε := by sorry

/-- At the centre `b` of a cell the second derivative of the solution in every direction is
`1 / 2`. -/
theorem IsVoltage.iteratedFDeriv_center (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) (v : ℂ) :
    iteratedFDeriv ℝ 2 u (center q d) ![v, v] = ‖v‖ ^ 2 / 2 := by sorry

/-- In the triangle `tile q d` the voltage is minimal at the centre `b`, and only there. -/
theorem IsVoltage.center_lt (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) {z : ℂ} (hz : z ∈ region (lattice d α) ε) (hzT : z ∈ tile q d)
    (hne : z ≠ center q d) : u (center q d) < u z := by sorry

/-- **Section 6.** The voltage is minimal at the centre of the cell. -/
theorem IsVoltage.center_le (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) {z : ℂ} (hz : z ∈ region (lattice d α) ε) :
    u (center q d) ≤ u z := by sorry

/-- **Section 6.** The voltage is minimal only at the centres of the cells. -/
theorem IsVoltage.eq_center_iff (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεd : ε < d / 2) {z : ℂ} (hz : z ∈ region (lattice d α) ε) :
    u z = u (center q d) ↔
      z - center q d ∈ lattice d α ∨ z + center q d ∈ lattice d α := by sorry

end VoltageDrop
