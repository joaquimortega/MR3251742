/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Maximum

/-!
# Regularity up to the boundary of the pads

The solution extends smoothly across the boundary of an isolated pad (Schwarz reflection), so its
gradient has a limit there, which is normal to the circle and points to the centre of the pad. See
`blueprint/C_dirichlet.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {P : Set ℂ} {ε : ℝ} {u : ℂ → ℝ}

/-- **Schwarz reflection** in a circle for a harmonic function which vanishes on the circle. -/
theorem exists_harmonicAt_eventuallyEq {a z₀ : ℂ} (hε : 0 < ε) (hz₀ : ‖z₀ - a‖ = ε) {w : ℂ → ℝ}
    {U : Set ℂ} (hU : U ∈ 𝓝 z₀)
    (hw : ∀ z ∈ U, ε < ‖z - a‖ → InnerProductSpace.HarmonicAt w z)
    (hc : ContinuousOn w (U ∩ {z | ε ≤ ‖z - a‖})) (h0 : ∀ z ∈ U, ‖z - a‖ = ε → w z = 0) :
    ∃ W : ℂ → ℝ, InnerProductSpace.HarmonicAt W z₀ ∧
      ∀ᶠ z in 𝓝 z₀, ε ≤ ‖z - a‖ → W z = w z := by sorry

/-- The gradient of the solution has a limit at the boundary points of an isolated pad with centre
`a`; it is a negative multiple of `z₀ - a`, or zero. -/
theorem IsVoltage.exists_tendsto_fderiv (hu : IsVoltage P ε u) (hP : LocFinite P) (hε : 0 < ε)
    {a z₀ : ℂ} (ha : a ∈ P) (hsep : ∀ b ∈ P, b ≠ a → 2 * ε < ‖b - a‖) (hz₀ : ‖z₀ - a‖ = ε) :
    ∃ g ≤ (0 : ℝ), ∀ v : ℂ,
      Tendsto (fun z ↦ fderiv ℝ u z v) (𝓝[region P ε] z₀) (𝓝 (g * ⟪z₀ - a, v⟫_ℝ)) := by sorry

end VoltageDrop
