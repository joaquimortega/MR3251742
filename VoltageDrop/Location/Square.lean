/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Location.Derivative
public import VoltageDrop.Location.Tile

/-!
# The square lattice: signs of the derivatives

The first proof of Section 6: `v_y` is harmonic, vanishes on the lines of symmetry and has a sign on
the arcs. See `blueprint/D_location.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {ε : ℝ} {u : ℂ → ℝ}

/-- **Section 6, square lattice**: in the quarter `[0, 1/2]²` of the cell the voltage decreases in
the direction of the real axis. -/
theorem IsVoltage.fderiv_one_nonpos_square (hu : IsVoltage squareLattice ε u) (hε : 0 < ε)
    (hε' : ε < 1 / 2) {z : ℂ} (hz : z ∈ region squareLattice ε) (h0 : 0 ≤ z.re)
    (h1 : z.re ≤ 1 / 2) (h2 : 0 ≤ z.im) (h3 : z.im ≤ 1 / 2) : fderiv ℝ u z 1 ≤ 0 := by sorry

/-- **Section 6, square lattice**: in the quarter `[0, 1/2]²` of the cell the voltage decreases in
the direction of the imaginary axis. -/
theorem IsVoltage.fderiv_I_nonpos_square (hu : IsVoltage squareLattice ε u) (hε : 0 < ε)
    (hε' : ε < 1 / 2) {z : ℂ} (hz : z ∈ region squareLattice ε) (h0 : 0 ≤ z.re)
    (h1 : z.re ≤ 1 / 2) (h2 : 0 ≤ z.im) (h3 : z.im ≤ 1 / 2) : fderiv ℝ u z I ≤ 0 := by sorry

end VoltageDrop
