/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Region

/-!
# The hexagonal arrangement: the lattices `BR` and `R`

See `blueprint/H_hexagon.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

/-- `BR = √(2/3) Λ`, with `Λ` the triangular lattice of (4.3). -/
theorem mem_blackRed_iff {z : ℂ} :
    z ∈ lattice hexSide (exp (π / 3 * I)) ↔ (√(3 / 2) : ℝ) * z ∈ triangularLattice := by sorry

/-- `R = √2 β Λ`, with `β = e^{πi/6}`. -/
theorem mem_redLattice_iff {z : ℂ} :
    z ∈ redLattice ↔ z / (√2 * exp (π / 6 * I)) ∈ triangularLattice := by sorry

/-- `R` is contained in `BR`. -/
theorem redLattice_subset : redLattice ⊆ lattice hexSide (exp (π / 3 * I)) := by sorry

/-- The origin is the centre of a hexagon. -/
theorem zero_mem_redLattice : (0 : ℂ) ∈ redLattice := by sorry

/-- The point `d₃` is a vertex of a hexagon. -/
theorem hexSide_mem_hexagonalVertices : (hexSide : ℂ) ∈ hexagonalVertices := by sorry

/-- The vertices of the hexagons are the centres of the triangles of the lattice `R`. -/
theorem center_mem_of_mem_hexagonalVertices {a : ℂ} (ha : a ∈ hexagonalVertices) :
    a / (√2 * exp (π / 6 * I)) - center 6 triSide ∈ triangularLattice ∨
      a / (√2 * exp (π / 6 * I)) + center 6 triSide ∈ triangularLattice := by sorry

/-- The set of vertices is invariant under translation by the points of `R`. -/
theorem add_mem_hexagonalVertices_iff {z l : ℂ} (hl : l ∈ redLattice) :
    z + l ∈ hexagonalVertices ↔ z ∈ hexagonalVertices := by sorry

/-- The set of vertices is locally finite. -/
theorem locFinite_hexagonalVertices : LocFinite hexagonalVertices := by sorry

/-- The distance between two vertices is at least `d₃`. -/
theorem hexSide_le_norm_sub {a b : ℂ} (ha : a ∈ hexagonalVertices) (hb : b ∈ hexagonalVertices)
    (hab : a ≠ b) : hexSide ≤ ‖a - b‖ := by sorry

/-- The vertices are at distance at least `d₃` from the centres of the hexagons. -/
theorem hexSide_le_norm {a l : ℂ} (ha : a ∈ hexagonalVertices) (hl : l ∈ redLattice) :
    hexSide ≤ ‖a - l‖ := by sorry

/-- The constant `hexCubicConst` in terms of the lattice of (4.3). -/
theorem hexCubicConst_eq :
    hexCubicConst = 1 / (√2) ^ 3 *
      (1 / 3 * ∑' l : triangularLattice, 1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) := by sorry

end VoltageDrop
