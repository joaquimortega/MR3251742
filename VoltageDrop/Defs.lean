/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

T. Carroll, J. Ortega-Cerdà, *The maximum voltage drop in an on-chip power distribution network:
analysis of square, triangular and hexagonal power pad arrangements*, European J. Appl. Math. **25**
(2014), 531–551 (MR3251742).

This file imports only `Mathlib` and contains the definitions that appear in the main theorems.

## Conventions

* The lattice (4.2) with generators `d` and `α d` is the set `lattice d α`. The two cases of (4.3)
  are the two constructors of `IsParam q d α`.
* The functions `σ` and `ζ` of (4.4), (4.5) are defined for any set `Λ`; the products and sums run
  over the points of `Λ` different from `0`.
* The pads are the closed discs of radius `ε` with centres in a set `P`, and `region P ε` is the
  domain `Ω_ε` between the pads.
* The paper speaks of "the solution" of `Δu = 1` in `Ω_ε`, `u = 0` on `∂Ω_ε`. The domain is
  unbounded and the solution is unique only among functions that do not grow; `IsVoltage` asks for
  a bounded solution.
-/

open Complex Set Metric
open scoped InnerProductSpace Laplacian Real

@[expose] public noncomputable section

namespace VoltageDrop

/-! ## Lattices -/

/-- The lattice (4.2) of the points `m d + n α d`, with `m` and `n` integers. -/
def lattice (d α : ℂ) : Set ℂ := {z | ∃ m n : ℤ, z = m * d + n * (α * d)}

/-- The distance `d₂ = √2 / 3^(1/4)` between neighbouring pads in the triangular arrangement. -/
def triSide : ℝ := √2 / 3 ^ (1 / 4 : ℝ)

/-- The distance `d₃ = 2 / 27^(1/4)` between neighbouring pads in the hexagonal arrangement. -/
def hexSide : ℝ := 2 / 27 ^ (1 / 4 : ℝ)

/-- The two cases of (4.3): `(q, d, α)` is `(4, 1, i)` for the square lattice and
`(6, √2 / 3^(1/4), e^{πi/3})` for the triangular lattice. -/
inductive IsParam : ℕ → ℝ → ℂ → Prop
  /-- The square lattice. -/
  | square : IsParam 4 1 I
  /-- The triangular lattice. -/
  | triangular : IsParam 6 triSide (exp (π / 3 * I))

/-- The centres of the pads in the square arrangement. -/
def squareLattice : Set ℂ := lattice 1 I

/-- The centres of the pads in the triangular arrangement. -/
def triangularLattice : Set ℂ := lattice triSide (exp (π / 3 * I))

/-- The lattice `R` of the centres of the hexagons (the red points of Figure 2). -/
def redLattice : Set ℂ := lattice (√3 * hexSide * exp (π / 6 * I)) (exp (π / 3 * I))

/-- The centres of the pads in the hexagonal arrangement: the vertices of the hexagons, which are
the points of the triangular lattice `BR` of side `d₃` that are not in `R`. The origin is the centre
of a hexagon. -/
def hexagonalVertices : Set ℂ := lattice hexSide (exp (π / 3 * I)) \ redLattice

/-! ## The functions `σ` and `ζ` -/

/-- The Weierstrass `σ`-function (4.4). -/
def sigma (Λ : Set ℂ) (z : ℂ) : ℂ :=
  z * ∏' l : ↥(Λ \ {0}), (1 - z / l) * exp (z / l + z ^ 2 / (2 * l ^ 2))

/-- The Weierstrass `ζ`-function (4.5). -/
def zeta (Λ : Set ℂ) (z : ℂ) : ℂ :=
  1 / z + ∑' l : ↥(Λ \ {0}), (1 / (z - l) + 1 / l + z / l ^ 2)

/-- The function `h(z) = -(2π)⁻¹ log |σ(z)| + |z|² / 4` of Lemma 2. -/
def potential (Λ : Set ℂ) (z : ℂ) : ℝ := -(1 / (2 * π)) * Real.log ‖sigma Λ z‖ + ‖z‖ ^ 2 / 4

/-- The constant `A_q = q⁻¹ ∑ |λ|^{-q}` of Lemma 3. -/
def latticeConst (q : ℕ) (Λ : Set ℂ) : ℝ := 1 / q * ∑' l : ↥(Λ \ {0}), 1 / ‖(l : ℂ)‖ ^ q

/-- The constant `3⁻¹ ∑ |λ - A|^{-3}`, with `λ` in the lattice `R` and `A = d₃` a vertex of a
hexagon, in the explicit form of the error term of (3.3). -/
def hexCubicConst : ℝ := 1 / 3 * ∑' l : redLattice, 1 / ‖(l : ℂ) - hexSide‖ ^ 3

/-! ## The voltage -/

/-- The domain `Ω_ε`: the plane without the closed discs of radius `ε` and centres in `P`. -/
def region (P : Set ℂ) (ε : ℝ) : Set ℂ := (⋃ a ∈ P, closedBall a ε)ᶜ

/-- `u` is the solution of the boundary value problem (2.1), `Δu = 1` in `Ω_ε` and `u = 0` on
`∂Ω_ε`: it is of class `C²` in `Ω_ε`, continuous on the closure and bounded. -/
structure IsVoltage (P : Set ℂ) (ε : ℝ) (u : ℂ → ℝ) : Prop where
  /-- `u` is of class `C²` between the pads. -/
  contDiffOn : ContDiffOn ℝ 2 u (region P ε)
  /-- `Δu = 1` between the pads. -/
  laplacian_eq : ∀ z ∈ region P ε, Δ u z = 1
  /-- `u` is continuous up to the boundary of the pads. -/
  continuousOn : ContinuousOn u (closure (region P ε))
  /-- `u = 0` on the boundary of the pads. -/
  eq_zero : ∀ z ∈ frontier (region P ε), u z = 0
  /-- `u` is bounded. -/
  bounded : ∃ C : ℝ, ∀ z ∈ region P ε, |u z| ≤ C

/-- The maximum voltage drop `V_max(ε)`: the supremum of `-u` in `Ω_ε`, where `u` is the solution of
(2.1). -/
def maxDrop (P : Set ℂ) (ε : ℝ) : ℝ :=
  sSup {v | ∃ u, IsVoltage P ε u ∧ ∃ z ∈ region P ε, v = -u z}

/-! ## The constants of Theorem 2 and of Section 5 -/

/-- The constant `C_M` of (4.32). -/
def squareConst : ℝ := 1 / π * Real.log (Real.Gamma (1 / 4)) - 1 / (2 * π) * Real.log (2 * √(2 * π))

/-- The constant `C_Y` of (4.34). -/
def triConst : ℝ :=
  3 / (2 * π) * Real.log (Real.Gamma (1 / 3)) - 1 / (2 * π) * Real.log (2 * √2 * π) +
    1 / (8 * π) * Real.log 3

/-- The constant of the hexagonal arrangement in (3.3): `|A|² / 8 - (2π)⁻¹ log |σ_R(A)|`, with
`|A|² = 4 / (3√3)` and the value of `σ_R(A)` given in Section 5. -/
def hexConst : ℝ :=
  1 / (6 * √3) - 1 / (2 * π) *
    Real.log (√2 * (Real.exp (π / (3 * √3)) * (2 * √2 * π) /
      (3 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 3) ^ 3)))

end VoltageDrop
