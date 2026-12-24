# Quality pass (Tau Ceti filters)

Four passes by agents that had not planned the files (`GUIDE_quality.md`): Lattice, Sigma, Values; Dirichlet, Location; Hexagon, Bounds, Density, Main; Numerics. Then a final one on the whole project.

**Results**
* `#lint in VoltageDrop`: 0 errors in 536 declarations with 14 linters. The build has no warning with the Mathlib standard linter set. No linter is suppressed.
* No proof is longer than 100 lines and no file longer than 1000. Every public declaration has a docstring.
* 32 main theorems, axioms `propext`, `Classical.choice`, `Quot.sound` only.

**Duplicates removed.** The files were written at the same time, so some facts were proved more than once. Now there is one copy: `exp_pi_div_three_mul_I`, `triSide_sq`, `hexSide_sq`, `re_center`, `im_center`, `IsParam.pow_mul_mem_iff` (`Lattice/Basic`), `isClosed_lattice` (`Lattice/Pair`), `mem_region_image_mul_iff` (`Dirichlet/Region`), the coordinates in a lattice (`Numerics/LineSeries`), the comparison of the solution with a bounded function with Laplacian 1 (`IsVoltage.abs_sub_add_const_le`, `Bounds`, for Theorem 1 and for (3.3)).

**Replaced by library results.** The Laplacian of `‖z‖²`, of a function composed with a holomorphic one and at a minimum, the lattice of a pair of periods and `℘` at the conjugate point (Tau Ceti); factors of `X^q - a^q`, sums of even functions over `ℤ` (Mathlib). The libraries were searched by name and keyword; `exact?` was not used systematically.

**Structure.** `Main.lean` has only short proofs; the estimates for the order of the arrangements are in `Comparison.lean`. The passage from lattice sums to sums over lines is in `Numerics/LineSeries.lean`.

**Changes of the reviewed statements.** One: `potential_neg` holds for all `d` and `α` (it was stated for the two lattices). It is not a main theorem.

**Left as it is.** `sigma_add_mul_sigma_sub` and `sigma_two_mul` (`Values/Product`) are also in the module `Weierstrass/Addition` of Tau Ceti, and the harmonicity of derivatives in `Harmonic/Deriv`; these modules are not compiled in the package store used here.
