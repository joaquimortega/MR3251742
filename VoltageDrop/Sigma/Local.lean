/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Sigma.Periodic

/-!
# The `σ`-function near the origin and near the centre of a triangle

Lemma 3 of the paper and, by the same method, the behaviour of `h` near the centre of a triangle,
which Section 5 uses. See `blueprint/B_sigma.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d : ℝ} {α : ℂ}

/-- **Identity (4.24).** -/
theorem IsParam.sigma_pow (h : IsParam q d α) (z : ℂ) :
    sigma (lattice d α) z ^ q =
      z ^ q * ∏' l : ↥(lattice d α \ {0}), (1 - z ^ q / (l : ℂ) ^ q) := by sorry

/-- **Identity (4.25).** -/
theorem IsParam.log_norm_sigma (h : IsParam q d α) {z : ℂ} (hz : z ∉ lattice d α) :
    Real.log ‖sigma (lattice d α) z‖ = Real.log ‖z‖ +
      1 / q * ∑' l : ↥(lattice d α \ {0}), Real.log ‖1 - z ^ q / (l : ℂ) ^ q‖ := by sorry

/-- **Estimate (4.26).** -/
theorem abs_log_norm_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 3 / 5) :
    |Real.log ‖1 - w‖| ≤ (1 + ‖w‖) * ‖w‖ := by sorry

/-- **Lemma 3**, the estimate (4.21). -/
theorem IsParam.abs_log_norm_sigma_sub_le (h : IsParam q d α) {z : ℂ} (hz : ‖z‖ ^ q ≤ 3 / 5) :
    |Real.log ‖sigma (lattice d α) z‖ - Real.log ‖z‖| ≤
      latticeConst q (lattice d α) * (‖z‖ ^ q + ‖z‖ ^ (2 * q)) := by sorry

/-- A sharper form of Lemma 3 for the square lattice: the four points of the lattice with modulus
`1` and the four points with modulus `√2`, which have fourth powers `1` and `-4`, are considered
together. -/
theorem abs_log_norm_sigma_square_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |Real.log ‖sigma squareLattice z‖ - Real.log ‖z‖| ≤
      (3 / 4 * ‖z‖ ^ 4 + 1 / 4 * ‖z‖ ^ 8) * (1 + (3 / 4 * ‖z‖ ^ 4 + 1 / 4 * ‖z‖ ^ 8)) +
        (latticeConst 4 squareLattice - 5 / 4) * (‖z‖ ^ 4 * (1 + ‖z‖ ^ 4 / 16)) := by sorry

/-- The analogue of (4.25) at the centre `b` of a triangle: the function `h` near `b`. -/
theorem potential_center_add {ζ : ℂ}
    (hζ : center 6 triSide + ζ ∉ triangularLattice) :
    potential triangularLattice (center 6 triSide + ζ) =
      potential triangularLattice (center 6 triSide) + ‖ζ‖ ^ 2 / 4 -
        1 / (6 * π) * ∑' l : triangularLattice,
          Real.log ‖1 - ζ ^ 3 / ((l : ℂ) - center 6 triSide) ^ 3‖ := by sorry

/-- The analogue of Lemma 3 at the centre `b` of a triangle. -/
theorem abs_potential_center_add_sub_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ ‖center 6 triSide‖ / 2) :
    |potential triangularLattice (center 6 triSide + ζ) -
        potential triangularLattice (center 6 triSide) - ‖ζ‖ ^ 2 / 4| ≤
      1 / (2 * π) * (9 / 8 * ‖ζ‖ ^ 3 *
        (1 / 3 * ∑' l : triangularLattice, 1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3)) := by sorry

/-- A sharper form of `abs_potential_center_add_sub_le`: the three points of the lattice nearest to
`b` and the three points at distance `2 |b|`, for which the cubes of `λ - b` have opposite signs,
are considered together. Here `w = |ζ|³ / |b|³`. -/
theorem abs_potential_center_add_sub_le_sharp {ζ : ℂ} (hζ : ‖ζ‖ ≤ ‖center 6 triSide‖ / 2) {w : ℝ}
    (hw : w = ‖ζ‖ ^ 3 / ‖center 6 triSide‖ ^ 3) :
    |potential triangularLattice (center 6 triSide + ζ) -
        potential triangularLattice (center 6 triSide) - ‖ζ‖ ^ 2 / 4| ≤
      1 / (2 * π) * ((7 / 8 * w + 1 / 8 * w ^ 2) * (1 + (7 / 8 * w + 1 / 8 * w ^ 2)) +
        9 / 8 * (‖ζ‖ ^ 3 * (1 / 3 * ∑' l : triangularLattice,
          1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) - 9 / 8 * w)) := by sorry

end VoltageDrop
