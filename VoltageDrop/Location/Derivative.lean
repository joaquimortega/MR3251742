/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Boundary

/-!
# A minimum principle for derivatives of the solution

The derivatives of the solution are harmonic. The minimum principle is used in regions with parts of
the boundary where an even reflection is possible, or where the derivative of the function in an
oblique direction is known. See `blueprint/D_location.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {P : Set ℂ} {ε : ℝ} {u : ℂ → ℝ}

/-- The solution is smooth between the pads. -/
theorem IsVoltage.contDiffAt (hu : IsVoltage P ε u) (hP : LocFinite P) {z : ℂ}
    (hz : z ∈ region P ε) (n : ℕ) : ContDiffAt ℝ n u z := by sorry

/-- The derivatives of the solution are harmonic. -/
theorem IsVoltage.laplacian_fderiv (hu : IsVoltage P ε u) (hP : LocFinite P) {z : ℂ}
    (hz : z ∈ region P ε) (v : ℂ) : Δ (fun w ↦ fderiv ℝ u w v) z = 0 := by sorry

/-- A function with negative Laplacian at `z` does not have a local minimum at `z`. -/
theorem not_isLocalMin_of_laplacian_neg {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hΔ : Δ f z < 0) : ¬IsLocalMin f z := by sorry

/-- **Section 2**: the voltage between the pads is negative. -/
theorem IsVoltage.neg (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty) (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ region P ε) : u z < 0 := by sorry

/-- **Minimum principle.** Let `K` be a compact set of points at distance at least `ε` from the
centres of the pads, which are disjoint. Let `f` be a derivative of the solution and `p` a bounded
function such that, for small `δ > 0`, no point of `K` between the pads is a minimum in `K` of
`f + δ p` with negative value. If `f` has nonnegative limits at the points of `K` on the boundary of
the pads, then `f ≥ 0` on `K`. -/
theorem IsVoltage.fderiv_nonneg_of_forall_not_isMinOn (hu : IsVoltage P ε u) (hP : LocFinite P)
    (hε : 0 < ε) (hsep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 2 * ε < ‖a - b‖) {K : Set ℂ}
    (hK : IsCompact K) (hKP : ∀ z ∈ K, ∀ a ∈ P, ε ≤ ‖z - a‖) {v : ℂ} {p : ℂ → ℝ}
    (hp : Continuous p) (hp0 : ∀ z ∈ K, 0 ≤ p z)
    (harc : ∀ z ∈ K, ∀ a ∈ P, ‖z - a‖ = ε → ⟪z - a, v⟫_ℝ ≤ 0)
    (hmin : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ K ∩ region P ε, fderiv ℝ u z v + δ * p z < 0 →
      ¬IsMinOn (fun w ↦ fderiv ℝ u w v + δ * p w) (K ∩ region P ε) z) :
    ∀ z ∈ K ∩ region P ε, 0 ≤ fderiv ℝ u z v := by sorry

end VoltageDrop
