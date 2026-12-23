/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Region
public import TauCeti.Analysis.PDE.Perron.Barrier

/-!
# The maximum principle between the pads, uniqueness and symmetry

The domain is unbounded. For bounded functions the maximum principle holds, because
`log (|z - a| / ε)`, with `a` the centre of a pad, is positive and harmonic in the domain and tends
to infinity. See `blueprint/C_dirichlet.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {P : Set ℂ} {ε M : ℝ} {u v f : ℂ → ℝ}

/-- **Maximum principle** for functions bounded above. -/
theorem LocFinite.le_of_laplacian_nonneg (hP : LocFinite P) (hne : P.Nonempty) (hε : 0 < ε)
    (hf : ContDiffOn ℝ 2 f (region P ε)) (hΔ : ∀ z ∈ region P ε, 0 ≤ Δ f z)
    (hc : ContinuousOn f (closure (region P ε))) (hb : BddAbove (f '' region P ε))
    (hM : ∀ z ∈ frontier (region P ε), f z ≤ M) : ∀ z ∈ closure (region P ε), f z ≤ M := by sorry

/-- The voltage between the pads is not positive. -/
theorem IsVoltage.nonpos (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty)
    (hε : 0 < ε) : ∀ z ∈ closure (region P ε), u z ≤ 0 := by sorry

/-- Comparison of the solution with another function with the same Laplacian. -/
theorem IsVoltage.abs_sub_le (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty)
    (hε : 0 < ε) (hv : ContDiffOn ℝ 2 v (region P ε)) (hΔ : ∀ z ∈ region P ε, Δ v z = 1)
    (hc : ContinuousOn v (closure (region P ε))) (hb : ∃ C : ℝ, ∀ z ∈ region P ε, |v z| ≤ C)
    (hM : ∀ z ∈ frontier (region P ε), |v z| ≤ M) :
    ∀ z ∈ closure (region P ε), |u z - v z| ≤ M := by sorry

/-- **Uniqueness** of the solution of (2.1). -/
theorem IsVoltage.eqOn (hu : IsVoltage P ε u) (hv : IsVoltage P ε v) (hP : LocFinite P)
    (hne : P.Nonempty) (hε : 0 < ε) : EqOn u v (closure (region P ε)) := by sorry

/-- An isometry `z ↦ T z + c` of the plane which preserves the set of centres transforms solutions
in solutions. -/
theorem IsVoltage.comp_isometry (hu : IsVoltage P ε u) (T : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ)
    (hT : ∀ z, T z + c ∈ P ↔ z ∈ P) : IsVoltage P ε fun z ↦ u (T z + c) := by sorry

/-- The solution has the symmetries of the set of centres. -/
theorem IsVoltage.apply_isometry (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty)
    (hε : 0 < ε) (T : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (hT : ∀ z, T z + c ∈ P ↔ z ∈ P) {z : ℂ}
    (hz : z ∈ closure (region P ε)) : u (T z + c) = u z := by sorry

/-- The derivative of the solution has the symmetries of the set of centres. -/
theorem IsVoltage.fderiv_isometry (hu : IsVoltage P ε u) (hP : LocFinite P) (hne : P.Nonempty)
    (hε : 0 < ε) (T : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (hT : ∀ z, T z + c ∈ P ↔ z ∈ P) {z : ℂ}
    (hz : z ∈ region P ε) (v : ℂ) : fderiv ℝ u (T z + c) (T v) = fderiv ℝ u z v := by sorry

/-- **The scaling law of Section 2.** -/
theorem IsVoltage.scale (hu : IsVoltage P ε u) {r : ℝ} (hr : 0 < r) :
    IsVoltage ((fun z ↦ r * z) '' P) (r * ε) fun w ↦ r ^ 2 * u (w / r) := by sorry

end VoltageDrop
