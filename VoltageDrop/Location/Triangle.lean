/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Location.Derivative
public import VoltageDrop.Location.Tile

/-!
# The triangular lattice: signs of the derivatives

The Claim of Section 6. The paper proves the positivity of the derivative along the medians by a
continuation in the radius of the pads. Here it is proved directly for each radius, with the minimum
principle in the triangle `tile 6 d`; the second part of the argument, in the region bounded by two
medians, is the one of the paper. See `blueprint/D_location.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {ε : ℝ} {u : ℂ → ℝ}

/-- **Section 6, triangular lattice**: in the triangle `tile 6 d` the voltage decreases in the
direction of the side of the triangle of pads. -/
theorem IsVoltage.fderiv_one_nonpos_triangular (hu : IsVoltage triangularLattice ε u) (hε : 0 < ε)
    (hε' : ε < triSide / 2) {z : ℂ} (hz : z ∈ region triangularLattice ε)
    (hzT : z ∈ tile 6 triSide) : fderiv ℝ u z 1 ≤ 0 := by sorry

/-- The derivative along the median is nonpositive: the gradient points to the vertex. -/
theorem IsVoltage.fderiv_center_nonpos_triangular (hu : IsVoltage triangularLattice ε u)
    (hε : 0 < ε) (hε' : ε < triSide / 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hz : t * center 6 triSide ∈ region triangularLattice ε) :
    fderiv ℝ u (t * center 6 triSide) (center 6 triSide) ≤ 0 := by sorry

/-- **Section 6, triangular lattice**: in the triangle `tile 6 d` the voltage decreases in the
direction orthogonal to the side. -/
theorem IsVoltage.fderiv_I_nonpos_triangular (hu : IsVoltage triangularLattice ε u) (hε : 0 < ε)
    (hε' : ε < triSide / 2) {z : ℂ} (hz : z ∈ region triangularLattice ε)
    (hzT : z ∈ tile 6 triSide) : fderiv ℝ u z I ≤ 0 := by sorry

end VoltageDrop
