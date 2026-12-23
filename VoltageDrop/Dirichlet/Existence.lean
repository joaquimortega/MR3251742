/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Maximum

/-!
# Existence of the solution

Perron's method in the intersections of the domain with large discs, and passage to the limit with
the barrier `log (|z - a| / ε)`. See `blueprint/C_dirichlet.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {P : Set ℂ} {ε C : ℝ}

/-- The Dirichlet problem with bounded continuous boundary values has a bounded solution. -/
theorem LocFinite.exists_harmonicOnNhd (hP : LocFinite P) (hne : P.Nonempty) (hε : 0 < ε)
    {g : ℂ → ℝ} (hg : ContinuousOn g (frontier (region P ε)))
    (hC : ∀ z ∈ frontier (region P ε), |g z| ≤ C) :
    ∃ f : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd f (region P ε) ∧
      ContinuousOn f (closure (region P ε)) ∧ EqOn f g (frontier (region P ε)) ∧
      ∀ z ∈ region P ε, |f z| ≤ C := by sorry

/-- The problem (2.1) has a solution if there is a bounded function with Laplacian `1`. -/
theorem LocFinite.exists_isVoltage (hP : LocFinite P) (hne : P.Nonempty) (hε : 0 < ε)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 2 v (region P ε)) (hΔ : ∀ z ∈ region P ε, Δ v z = 1)
    (hc : ContinuousOn v (closure (region P ε)))
    (hb : ∃ C : ℝ, ∀ z ∈ closure (region P ε), |v z| ≤ C) : ∃ u, IsVoltage P ε u := by sorry

end VoltageDrop
