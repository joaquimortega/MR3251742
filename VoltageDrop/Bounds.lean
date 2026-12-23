/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Sigma.Local
public import VoltageDrop.Dirichlet.Existence
public import VoltageDrop.Location.Center

/-!
# Theorem 1, and the maximum voltage drop in terms of the solution

See `blueprint/G_theorems.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d ε : ℝ} {α : ℂ} {u : ℂ → ℝ}

/-- The problem (4.27) has a solution. -/
theorem IsParam.exists_isVoltage (h : IsParam q d α) (hε : 0 < ε) :
    ∃ u, IsVoltage (lattice d α) ε u := by sorry

/-- `ε < d / 2` implies the hypothesis `ε^q ≤ 3 / 5` of Lemma 3. -/
theorem IsParam.pow_le (h : IsParam q d α) (hε : 0 < ε) (hεd : ε < d / 2) :
    ε ^ q ≤ 3 / 5 := by sorry

/-- **Theorem 1**, the estimate (4.29) of the function `h_ε` defined by (4.28). -/
theorem IsVoltage.abs_sub_potential_le (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) (hεq : ε ^ q ≤ 3 / 5) {z : ℂ} (hz : z ∈ region (lattice d α) ε) :
    |u z - (potential (lattice d α) z + 1 / (2 * π) * Real.log ε - ε ^ 2 / 4)| ≤
      latticeConst q (lattice d α) / (2 * π) * (ε ^ q + ε ^ (2 * q)) := by sorry

/-- If the solution has a minimum at `b`, the maximum voltage drop is `-u(b)`. -/
theorem IsVoltage.maxDrop_eq {P : Set ℂ} (hu : IsVoltage P ε u) (hP : LocFinite P)
    (hne : P.Nonempty) (hε : 0 < ε) {b : ℂ} (hb : b ∈ region P ε)
    (hmin : ∀ z ∈ region P ε, u b ≤ u z) : maxDrop P ε = -u b := by sorry

/-- The voltage drop at a point is at most the maximum voltage drop. -/
theorem IsVoltage.neg_le_maxDrop {P : Set ℂ} (hu : IsVoltage P ε u) (hP : LocFinite P)
    (hne : P.Nonempty) (hε : 0 < ε) {b : ℂ} (hb : b ∈ region P ε) :
    -u b ≤ maxDrop P ε := by sorry

/-- The maximum voltage drop in the square and in the triangular arrangement, up to the error of
Theorem 1. -/
theorem IsParam.abs_maxDrop_sub_le (h : IsParam q d α) (hε : 0 < ε) (hεd : ε < d / 2) :
    |maxDrop (lattice d α) ε - (1 / (2 * π) * Real.log (1 / ε) -
        potential (lattice d α) (center q d) + ε ^ 2 / 4)| ≤
      latticeConst q (lattice d α) / (2 * π) * (ε ^ q + ε ^ (2 * q)) := by sorry

end VoltageDrop
