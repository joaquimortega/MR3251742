/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Lattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma

/-!
# Comparison with the elliptic functions of Mathlib and Tau Ceti

The set `lattice d α` is the lattice of a `PeriodPair`, and the functions `σ` and `ζ` of the paper
are the functions `PeriodPair.weierstrassSigma` and `PeriodPair.weierstrassZeta` of Tau Ceti. See
`blueprint/A_lattice.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {d α : ℂ}

/-- The pair of periods `d`, `α d`. -/
def pair (d α : ℂ) (hd : d ≠ 0) (hα : 0 < α.im) : PeriodPair where
  ω₁ := d
  ω₂ := α * d
  indep := by sorry

/-- The lattice of the pair of periods is the lattice (4.2). -/
theorem coe_lattice_pair (hd : d ≠ 0) (hα : 0 < α.im) :
    ((pair d α hd hα).lattice : Set ℂ) = lattice d α := by sorry

/-- The sums `∑ |λ - a|^{-s}`, `s > 2`, over a lattice converge. -/
theorem summable_inv_norm_sub_pow (hd : d ≠ 0) (hα : 0 < α.im) (a : ℂ) {s : ℕ} (hs : 2 < s) :
    Summable fun l : lattice d α ↦ 1 / ‖(l : ℂ) - a‖ ^ s := by sorry

/-- The function (4.4) is the `σ`-function of Tau Ceti. -/
theorem sigma_coe_lattice (L : PeriodPair) (z : ℂ) :
    sigma (L.lattice : Set ℂ) z = L.weierstrassSigma z := by sorry

/-- The function (4.5) is the `ζ`-function of Tau Ceti. -/
theorem zeta_coe_lattice (L : PeriodPair) (z : ℂ) :
    zeta (L.lattice : Set ℂ) z = L.weierstrassZeta z := by sorry

end VoltageDrop
