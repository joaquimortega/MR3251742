/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Values.HalfPeriod

/-!
# The values of `σ` at the centres in terms of the Gamma function

Proof of the closed forms (4.32) and (4.34). See `blueprint/E_values.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

/-- `∫₀¹ (1 - s^q)^{-1/2} ds = √π Γ(1 + 1/q) / Γ(1/2 + 1/q)`. -/
theorem arcConst_eq_gamma {q : ℕ} (hq : 0 < q) :
    arcConst q = √π * Real.Gamma (1 + 1 / q) / Real.Gamma (1 / 2 + 1 / q) := by sorry

/-- The integral for the square lattice. -/
theorem arcConst_four : arcConst 4 = Real.Gamma (1 / 4) ^ 2 / (4 * √(2 * π)) := by sorry

/-- The integral for the triangular lattice. -/
theorem arcConst_six : arcConst 6 = Real.Gamma (1 / 3) ^ 3 / (2 ^ (7 / 3 : ℝ) * π) := by sorry

/-- The value `σ(b_s)` of the proof of Theorem 2. -/
theorem sigma_center_square :
    sigma squareLattice ((1 + I) / 2) =
      (2 * √π / Real.Gamma (1 / 4) ^ 2 * √2 : ℝ) * exp ((1 + I) * π / 4) := by sorry

/-- The value `σ(b_t)` of the proof of Theorem 2. -/
theorem sigma_center_triangular :
    sigma triangularLattice (1 / √3 * exp (π / 6 * I) * triSide) =
      (2 * √2 * π / (3 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3) * Real.exp (π / (3 * √3)) : ℝ) *
        exp (I * π / 6) := by sorry

/-- **Identities (4.32) and (4.35).** -/
theorem potential_center_square : potential squareLattice (center 4 1) = squareConst := by sorry

/-- **Identities (4.34) and (4.36).** -/
theorem potential_center_triangular :
    potential triangularLattice (center 6 triSide) = triConst := by sorry

/-- The constants of the triangular and of the hexagonal arrangement differ by `log 2 / (4π)`. -/
theorem hexConst_eq : hexConst = triConst - Real.log 2 / (4 * π) := by sorry

end VoltageDrop
