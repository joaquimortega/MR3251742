# Blueprint of MR3251742
T. Carroll, J. Ortega-Cerdà, *The maximum voltage drop in an on-chip power distribution network: analysis of square, triangular and hexagonal power pad arrangements*, European J. Appl. Math. **25** (2014), 531–551.

Statement-level definitions: `VoltageDrop/Defs.lean` (imports only Mathlib). Theorems in the form of the paper: `VoltageDrop/Main.lean`. Each document explains the statements and the proofs of its files.

| Document | Files | Results of the paper | Uses |
|---|---|---|---|
| `A_lattice.md` | `Lattice/{Basic,Pair}` | Section 4.1, (4.1)–(4.3), (4.10); bridge to Mathlib and Tau Ceti | – |
| `B_sigma.md` | `Sigma/{Basic,Periodic,Local}` | (4.4)–(4.26), Lemmas 1, 2, 3; the expansion at the centre of a triangle of Section 5 | A |
| `C_dirichlet.md` | `Dirichlet/{Region,Maximum,Existence,Boundary}` | the problem (2.1): existence, uniqueness, maximum principle, scaling law, regularity at the pads | A (last lemma only) |
| `D_location.md` | `Location/{Derivative,Tile,Square,Triangle,Center}` | Section 6 | A, C |
| `E_values.md` | `Values/{Product,HalfPeriod,Gamma}` | the values quoted from Abramowitz–Stegun, (4.32), (4.34)–(4.36) | A, B |
| `F_numerics.md` | `Numerics/{ArcConst,Constants}`; `Numerics/{Lines,LineSeries,ZetaBounds,HexLines,LatticeSums}` | decimals of (4.22), (4.23), (4.32), (4.34), (3.3) | E; A |
| `G_theorems.md` | `Bounds`, `Comparison`, `Density`, `Main` | Theorems 1, 2, (3.1), (3.2), areal densities, comparison | all |
| `H_hexagon.md` | `Hexagon/{Lattice,Drop}` | Section 5, (3.3) | A–C, E, G (`Bounds`) |

**Results of the literature.** None is a hypothesis. Proved here: the quasi-periodicity of `σ` and Legendre's identity (Hille; both are in Tau Ceti), the values of `σ` at the centres (Abramowitz–Stegun). The theorem of Lin and Wang on the critical points of the Green function of a torus, used by the paper in Section 6, is not needed.

**Deviations from the proofs of the paper** (reasons in the documents and in NOTEBOOK.md): (1) "the solution" is the bounded solution, and the maximum principle is proved for bounded functions in the unbounded domain; (2) the positivity of the derivative along the medians in Section 6, triangular case, is proved directly for each radius and not by continuation in the radius, of which the paper does not give some details; (3) the error term in Section 5 has an explicit constant; (4) the order of the three arrangements for *all* the sizes of the pads needs estimates a little sharper than Theorem 2 (the bounds (4.31), (4.33) are enough only for the triangular and the square one and `ε ≤ 0.467`; (3.3) has no explicit constant).

**Not formalized.** The physical model of Section 2 (also the reduction of `Δu = c` to `c = 1` and the interpretation as the exit time of a Brownian motion) and the measurements of Section 3 (Table 1). The presumption that in the hexagonal arrangement the maximum is at the centre of the hexagon, which the paper does not claim to prove. The remark on p. 548 that there are three saddle points at the midpoints of the sides of the triangle; it is not part of the Claim and has no proof in the paper.

**Conventions.** Constants and functions as in the paper. `|z|` is `‖z‖`. `h` is `potential Λ`, `b` is `center q d` (`b_s`, `b_t`).
