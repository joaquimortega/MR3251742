/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Values.Gamma

/-!
# Twelve decimal places of the constants

The integrals `arcConst 4` and `arcConst 6` are computed with an involution of the interval of
integration and a power series. See `blueprint/F_numerics.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

/-- The value of `C_M` in (4.32) is correct to 12 decimal places. -/
theorem abs_squareConst_sub_lt : |squareConst - 0.153418893205| < 5 / 10 ^ 13 := by sorry

/-- The value of `C_Y` in (4.34) is correct to 12 decimal places. -/
theorem abs_triConst_sub_lt : |triConst - 0.166549975068| < 5 / 10 ^ 13 := by sorry

/-- The value of the constant in (3.3) is correct to 12 decimal places. -/
theorem abs_hexConst_sub_lt : |hexConst - 0.111391075030| < 5 / 10 ^ 13 := by sorry

/-- The numerical value of `|σ(b_t)|` in Section 5 is correct to 12 decimal places. -/
theorem abs_norm_sigma_center_sub_lt :
    |‖sigma triangularLattice (center 6 triSide)‖ - 0.642836690101| < 5 / 10 ^ 13 := by sorry

end VoltageDrop
