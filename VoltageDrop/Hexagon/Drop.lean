/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Hexagon.Lattice
public import VoltageDrop.Bounds
public import VoltageDrop.Values.Gamma

/-!
# The voltage drop at the centre of a hexagon

Section 5 of the paper, with an explicit constant in the error term. See `blueprint/H_hexagon.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {ε : ℝ} {u : ℂ → ℝ}

/-- The function `v` of Section 5, without the constants `c_ε` and `d_ε`:
`v(z) = h(z / √(2/3)) - h(z / (√2 β))`, where `h` is the function of Lemma 2 for the triangular
lattice. The singularities at the points of `R` are removable, and the value at the origin is
`-log 3 / (4π)`. -/
theorem exists_hexagonal_function :
    ∃ v : ℂ → ℝ, (∀ z ∉ hexagonalVertices, ContDiffAt ℝ 2 v z ∧ Δ v z = 1) ∧
      (∀ z ∉ lattice hexSide (exp (π / 3 * I)),
        v z = potential triangularLattice ((√(3 / 2) : ℝ) * z) -
          potential triangularLattice (z / (√2 * exp (π / 6 * I)))) ∧
      v 0 = -(Real.log 3 / (4 * π)) ∧ (∀ z, ∀ l ∈ redLattice, v (z + l) = v z) ∧
      ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ z, (∀ a ∈ hexagonalVertices, ε ≤ ‖z - a‖) → |v z| ≤ C := by sorry

/-- The problem (2.1) has a solution in the hexagonal arrangement. -/
theorem exists_isVoltage_hexagonal (hε : 0 < ε) : ∃ u, IsVoltage hexagonalVertices ε u := by sorry

/-- The function `v` of Section 5 on the boundary of the pads. -/
theorem abs_hexagonal_function_sub_le (hε : 0 < ε) (hε' : ε < hexSide / 2) {a z : ℂ}
    (ha : a ∈ hexagonalVertices) (hz : ‖z - a‖ = ε) :
    |potential triangularLattice ((√(3 / 2) : ℝ) * z) -
        potential triangularLattice (z / (√2 * exp (π / 6 * I))) -
        (1 / (2 * π) * Real.log (1 / (√(3 / 2) * ε)) + ε ^ 2 / 4 - triConst)| ≤
      1 / (2 * π) * (latticeConst 6 triangularLattice *
        ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) + 9 / 8 * hexCubicConst * ε ^ 3) := by sorry

/-- **Formula (3.3)** with an explicit error term: the voltage drop at the centre of a hexagon. -/
theorem IsVoltage.abs_hexagonal_sub_le (hu : IsVoltage hexagonalVertices ε u) (hε : 0 < ε)
    (hε' : ε < hexSide / 2) :
    |-u 0 - (1 / (2 * π) * Real.log (1 / ε) - hexConst + ε ^ 2 / 4)| ≤
      1 / (2 * π) * (latticeConst 6 triangularLattice *
        ((√(3 / 2) * ε) ^ 6 + (√(3 / 2) * ε) ^ 12) + 9 / 8 * hexCubicConst * ε ^ 3) := by sorry

end VoltageDrop
