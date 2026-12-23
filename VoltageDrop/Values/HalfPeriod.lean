/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Values.Product
public import VoltageDrop.Sigma.Periodic

/-!
# The value of `σ` at the centre of a cell in terms of an integral

The paper takes these values from Abramowitz and Stegun (18.14.7, 18.14.9, 18.13.15, 18.13.28). They
are proved here: the function `√(e / ℘)`, `e = ℘(d / 2)`, inverts the integral
`∫₀ˣ (1 - s^q)^{-1/2} ds` on `[0, d / 2]`. See `blueprint/E_values.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate
open scoped PeriodPair

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d : ℝ} {α : ℂ}

/-- The pair of periods `d`, `α d` for the two lattices of (4.3). -/
def IsParam.periodPair (h : IsParam q d α) : PeriodPair :=
  pair d α (ofReal_ne_zero.2 h.pos.ne') h.im_pos

/-- The lattice of the pair of periods. -/
theorem IsParam.coe_lattice_periodPair (h : IsParam q d α) :
    (h.periodPair.lattice : Set ℂ) = lattice d α := by sorry

/-- `℘(α z) = α⁻² ℘(z)`. -/
theorem IsParam.weierstrassP_mul (h : IsParam q d α) (z : ℂ) :
    ℘[h.periodPair] (α * z) = (α ^ 2)⁻¹ * ℘[h.periodPair] z := by sorry

/-- `℘` commutes with the conjugation. -/
theorem IsParam.weierstrassP_conj (h : IsParam q d α) (z : ℂ) :
    ℘[h.periodPair] (conj z) = conj (℘[h.periodPair] z) := by sorry

/-- `℘` vanishes at the centre of the cell. -/
theorem IsParam.weierstrassP_center (h : IsParam q d α) :
    ℘[h.periodPair] (center q d) = 0 := by sorry

/-- The number `e = ℘(d / 2)` is positive, and the differential equation of `℘` is
`℘'² = 4 (℘³ - e² ℘)` for the square lattice and `℘'² = 4 (℘³ - e³)` for the triangular lattice. -/
theorem IsParam.exists_weierstrassP_half (h : IsParam q d α) :
    ∃ e : ℝ, 0 < e ∧ ℘[h.periodPair] (d / 2) = e ∧ ∀ z ∉ lattice d α,
      ℘'[h.periodPair] z ^ 2 =
        4 * (℘[h.periodPair] z ^ 3 - e ^ (q / 2) * ℘[h.periodPair] z ^ (3 - q / 2)) := by sorry

/-- The integral `∫₀¹ (1 - s^q)^{-1/2} ds`. -/
def arcConst (q : ℕ) : ℝ := ∫ s in (0 : ℝ)..1, 1 / √(1 - s ^ q)

/-- The half period in terms of `e = ℘(d / 2)`. -/
theorem IsParam.arcConst_eq (h : IsParam q d α) {e : ℝ} (he : 0 < e)
    (h2 : ℘[h.periodPair] (d / 2) = e) : arcConst q = √e * (d / 2) := by sorry

/-- The argument of `σ` at the centre `b` of the cell is that of `b`. -/
theorem IsParam.sigma_center (h : IsParam q d α) :
    sigma (lattice d α) (center q d) =
      ‖sigma (lattice d α) (center q d)‖ * exp (π / q * I) := by sorry

/-- The modulus of `σ` at the centre of a square. -/
theorem norm_sigma_center_square :
    ‖sigma squareLattice (center 4 1)‖ = Real.exp (π / 4) / (2 * arcConst 4) := by sorry

/-- The modulus of `σ` at the centre of a triangle. -/
theorem norm_sigma_center_triangular :
    ‖sigma triangularLattice (center 6 triSide)‖ ^ 3 =
      Real.exp (π / √3) * triSide ^ 3 / (16 * arcConst 6 ^ 3) := by sorry

end VoltageDrop
