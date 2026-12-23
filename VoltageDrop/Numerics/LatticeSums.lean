/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Lattice.Basic

/-!
# Numerical values of the lattice sums

The values (4.22) and (4.23), and a bound for the constant of the hexagonal arrangement. The
sums over the lines of the lattice are computed with the Lipschitz formula. See `blueprint/F_numerics.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

/-- `A_4` as a double sum, (4.22). -/
theorem latticeConst_four : latticeConst 4 squareLattice =
    1 / 4 * ∑' p : ({0}ᶜ : Set (ℤ × ℤ)), 1 / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ 2 := by sorry

/-- `A_6` as a double sum, (4.23). -/
theorem latticeConst_six : latticeConst 6 triangularLattice =
    √3 / 16 * ∑' p : ({0}ᶜ : Set (ℤ × ℤ)),
      1 / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2 + p.val.1 * p.val.2) ^ 3 := by sorry

/-- The first eight decimal places of `A_4` in (4.22) are correct (the value is
`1.5067030099…`). -/
theorem latticeConst_four_mem :
    latticeConst 4 squareLattice ∈ Ioo (1.50670300 : ℝ) 1.50670301 := by sorry

/-- The value (4.23) of `A_6` is correct to eight decimal places. -/
theorem abs_latticeConst_six_sub_lt :
    |latticeConst 6 triangularLattice - 0.69020942| < 5 / 10 ^ 9 := by sorry

/-- A bound for the constant of the cubic error term in the hexagonal arrangement (its value is
`2.1988…`). -/
theorem hexCubicConst_le : hexCubicConst ≤ 29 / 10 := by sorry

end VoltageDrop
