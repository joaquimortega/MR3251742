/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Hexagon.Lattice

/-!
# The areal density of the pads

Section 2: in the three arrangements there is one pad per unit of area, so the areal density of pads
of radius `ε` is `π ε²`. See `blueprint/G_theorems.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

/-- The number of points of `P` in a large disc divided by the area of the disc tends to `1`. -/
def HasUnitDensity (P : Set ℂ) : Prop :=
  Tendsto (fun R : ℝ ↦ ((P ∩ closedBall 0 R).ncard : ℝ) / (π * R ^ 2)) atTop (𝓝 1)

/-- The number of points of a lattice in a large disc divided by the area of the disc tends to the
inverse of the area of the cell. -/
theorem tendsto_ncard_lattice {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) :
    Tendsto (fun R : ℝ ↦ ((lattice d α ∩ closedBall 0 R).ncard : ℝ) / (π * R ^ 2)) atTop
      (𝓝 (1 / (‖d‖ ^ 2 * α.im))) := by sorry

/-- The two lattices of (4.3) have one point per unit of area. -/
theorem IsParam.hasUnitDensity {q : ℕ} {d : ℝ} {α : ℂ} (h : IsParam q d α) :
    HasUnitDensity (lattice d α) := by sorry

/-- The density of the vertices of the hexagonal tiling with side `s`. -/
theorem tendsto_ncard_hexagonal {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ ↦ (((lattice s (exp (π / 3 * I)) \
      lattice (√3 * s * exp (π / 6 * I)) (exp (π / 3 * I))) ∩ closedBall 0 R).ncard : ℝ) /
        (π * R ^ 2)) atTop (𝓝 (4 / (3 * √3 * s ^ 2))) := by sorry

/-- The hexagonal arrangement has one pad per unit of area. -/
theorem hasUnitDensity_hexagonalVertices : HasUnitDensity hexagonalVertices := by sorry

end VoltageDrop
