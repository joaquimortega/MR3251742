/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Lattice.Pair

/-!
# Two classical identities for the `σ`-function

The product formula for `σ(u + v) σ(u - v)` and the duplication formula, for any lattice. (They are
also in Tau Ceti, in a file with a very long chain of imports.) See `blueprint/E_values.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate
open scoped PeriodPair

@[expose] public noncomputable section

namespace VoltageDrop

/-- **Product formula**: `σ(u + v) σ(u - v) = (℘(v) - ℘(u)) σ(u)² σ(v)²`. -/
theorem sigma_add_mul_sigma_sub (L : PeriodPair) {u v : ℂ} (hu : u ∉ L.lattice)
    (hv : v ∉ L.lattice) :
    L.weierstrassSigma (u + v) * L.weierstrassSigma (u - v) =
      (℘[L] v - ℘[L] u) * L.weierstrassSigma u ^ 2 * L.weierstrassSigma v ^ 2 := by sorry

/-- **Duplication formula**: `σ(2z) = -℘'(z) σ(z)⁴`. -/
theorem sigma_two_mul (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassSigma (2 * z) = -℘'[L] z * L.weierstrassSigma z ^ 4 := by sorry

end VoltageDrop
