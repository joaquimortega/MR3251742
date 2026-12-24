# Referee 4: final review
Read: all pages of the PDF as images; `VoltageDropChallenge.lean`, `Defs.lean`, `Main.lean`, all module docstrings; NOTEBOOK, README, `blueprint/`, `formalization.yaml`; `fixed/` (diff against `base.tex`, CHANGES.md, both PDFs as images). Numerics: `scratch/rv4/num.py` (mpmath, 30 digits). Lean: `scratch/rv4/Sanity.lean` (elaborated with `scripts/lbuild --file`). State of the files: 24 December 2026, 01:10, while `Numerics/` was still being edited.

## 1. Verdicts
| Item | Verdict |
|---|---|
| 1. `VoltageDropChallenge.lean` | **accept**: the definitions are right, the 32 statements are true, faithful and not vacuous |
| 2. NOTEBOOK.md | **accept after minor changes**: every number and Lean name is right; nothing is claimed as an error that is not one; some imprecise sentences and a few omissions (m1–m7) |
| 3. README, blueprint/README, yaml, A–H | **accept after changes**: a placeholder in the yaml (M2), missing file, tables without the new modules (m8–m13) |
| 4. Corrected paper | **accept after one change**: the sentence added in Section 3 is not right for the hexagonal arrangement (M1). The new argument of Section 6 and the additions in Sections 4 and 5 are correct |
| 5. Docstrings | **accept** |

No blocker. Two majors.

## 2. Majors
**M1. `fixed/`, sentence added in Section 3 (`make_fixed.py`, tag 3; CHANGES.md).** The new text says that the triangular arrangement outperforms the square *and hexagonal* arrangements, by the error bounds, "for all pad sizes in Figure 3 (and for all ε ≤ 0.46)", and that this holds for all disjoint pads because "the error for the square arrangement becomes small enough".
(a) `0.467` comes from (4.31) and (4.33) only, so it concerns triangular against square. (b) For the hexagonal arrangement no range follows from the bounds of the paper: (3.3) has `O(ε³)` without a constant, as the preceding correction (tag 4) itself says. (c) For `ε > d₃/2 = 0.4387` the hexagonal pads overlap. (d) The reason given does not touch the hexagonal case. Proposed text:
> Thus, even at the limits of the error bounds, the triangular arrangement outperforms the square arrangement for all pad sizes in Figure 3 (and for all $\varepsilon\le 0.46$). In fact, for all $\varepsilon$ for which the pads are disjoint, the triangular arrangement is the best of the three and the hexagonal arrangement is the worst. To prove this, one considers together, in the proof of Lemma 3 for the square lattice, the terms with $|\lambda|=1$ and $|\lambda|=\sqrt2$, for which $\lambda^4=1$ and $\lambda^4=-4$, and one computes in a similar way an explicit constant for the error term in (3.3).

**M2. `formalization.yaml`, `wall_time: "test"`.** A placeholder. Put the real value or remove the field.

## 3. Item 1 in detail
- Text of the challenge = `Defs.lean` and `Main.lean` (definitions, statements and docstrings compared by script: 32/32 equal). The `run_cmd` lines only change the module name used for auxiliary names.
- **Definitions.** `lattice`, `triSide = 1.07457`, `hexSide = 0.877383`, the two cases of (4.3), `σ`, `ζ`: as printed. The product and the sum converge unconditionally, so `∏'`, `∑'` have no junk value. `redLattice` and `hexagonalVertices` agree with Figure 2 (vertices at angles `0`, `π/3`; `A = d₃`). `latticeConst`, `hexCubicConst` (value `2.19883`) and the three constants are right.
- **`IsVoltage`** is (2.1) with boundedness. The hypothesis is satisfiable for every `ε > 0` (`wellPosed_*`), and the solution is unique on the closure. **`maxDrop`** is therefore the supremum of `-u` for the only `u`. I proved in `Sanity.lean`, from the main theorems, that `maxDrop > 0` for the square and the triangular arrangement for all disjoint pads. Junk value `0` only if the region is empty, excluded in all theorems with an upper bound for `ε`; `maxDrop_scale` is true also then.
- **Junk values.** `lemma2`, second part, and `lemma3` at `z = 0` use `log 0 = 0` on both sides: true and harmless. The first part of `lemma2` excludes the lattice, as the paper.
- **Constants recomputed**: `A_4 = 1.50670300992`, `A_6 = 0.69020942453`, `C_M = 0.153418893205338`, `C_Y = 0.166549975068418`, `C_H = 0.111391075030255`, `|σ(b_t)| = 0.642836690101428`: all intervals are right.
- **Hypotheses.** `ε < d/2` in Theorem 1 is not written in the paper but is its situation. `hexagonal_drop`: the factors `√(3/2)`, `9/8` and `1/(2π)` agree with my computation. The comparisons have the full range of disjoint pads.
- Axioms of `claim_section6`, `maxDrop_order`, `lemma3_values`, `theorem2_values`, `hexagonal_value`: the three standard ones.

## 4. Minor findings
### NOTEBOOK.md
**m1. Entry 3.** "From (4.31) and (4.33) this follows only for ε ≤ 0.467" is true of triangular against square only (see M1), and the sharper estimate at the centre of a triangle is needed only for square against hexagonal (the simple one suffices for triangular against hexagonal up to `d₃/2`, and for square against hexagonal up to `0.4296`). Proposed: "From (4.31) and (4.33) the first inequality follows only for `ε ≤ 0.467` (…); for the hexagonal arrangement nothing explicit follows, because the error in (3.3) has no constant." and "For the comparison of the square and the hexagonal arrangements one does the same with …".
**m2. Entry 4, omissions of the same kind.** Section 1 (p. 532) and Section 7 (p. 550) speak of formulas for the *maximum* voltage drop in the three configurations; for the hexagonal one the formula is for the centre of a hexagon. In Figure 3 the curve "Hexagonal configuration, lower bound" is the main part of (3.3) without the error term (see the TeX), so it is not a proved lower bound. Add both.
**m3. Entry 8.** `lemma3_values` proves `1.50670300 < A_4 < 1.50670301`; this shows that the printed value is a truncation, but not that the rounded one is `…301`. Say so, or prove also `|A_4 - 1.50670301| < 5 / 10^9` (true: the difference is `8·10⁻¹¹`). Add the page of (4.22): p. 542. The value of `d₂` is not formalized.
**m4. Entry 9, omissions.** p. 551, [7]: "Lin, C.-S. and Chin-Lung, W." is "Lin, C.-S. and Wang, C.-L.". [5]: the title is "The local growth of power series". [6]: Section 13.2 is in volume II of Hille's book, which as far as I know is of 1962, not 1949 (check in MathSciNet). p. 547: "as in the Figure 4". The first two should be corrected in `fixed/` too.
**m5. Section 6, omissions.** p. 548: `v` is the Green function up to an additive constant. pp. 547–548, square: the text announces `v_y > 0` and proves `v_y ≥ 0`; strict inequality is by the strong maximum principle, and the maximum principle is again used in an unbounded domain (entry 2). p. 546: "as established in Section 6, `v_R` has a local minimum at `A`": Section 6 only quotes this from [7]; it follows from entry 5.
**m6. Entry 2.** For the hexagonal arrangement `0` is not a pad: write `log(|z-a|/ε)`, `a` the centre of a pad.
**m7.** `η₃ = πd\bar α/2`: write `πdᾱ/2`. "The notes of the implementation are at the end of the documents in `blueprint/`": only G and H have them; the others are in the module docstrings. Write "in the module docstrings and at the end of `blueprint/G`, `H`".

### README, blueprint, yaml
**m8. README, "Order of the arrangements"**; also `blueprint/README.md` (deviation 4), yaml (`note` of the source). Same imprecision as m1. Proposed for README: "The error bounds of the paper give `V^T < V^S` only for `ε ≤ 0.467`, and (3.3) has no explicit constant; here the order is proved for all `ε` for which the pads are disjoint, with sharper estimates (NOTEBOOK 3)."
**m9. README** names `blueprint/QUALITY_PASS.md`, which does not exist yet; `@CHECKS@` is to be filled.
**m10. `blueprint/README.md`, table.** Missing: `Comparison` (row G); in row F only `Constants`, `LatticeSums`, but `Numerics/` has also `ArcConst`, `HexLines`, `Lines`, `LineSeries`, `ZetaBounds`. The titles of F and G have the same gap.
**m11. yaml**: "About 10300 lines (29 files)": now 31 files; count again at the end.
**m12. Documents A–H.** All the names of project declarations exist. Statements now false or stale: G, implementation notes: the three estimates are not private lemmas of `Main` but the theorems `error_triangular_square`, `error_triangular_hexagonal`, `error_square_hexagonal` of `Comparison`; F: the bounds of `arcConst` are in `ArcConst`, those of `ζ(3)`, `ζ(5)` in `ZetaBounds`, the sums over lines in `Lines` and `HexLines`; B, (4.24): the formalized proof reindexes the product and does not multiply the values `σ(α^{-k}z)` (see `Sigma/Local`); D, `Center`: `u(-z) = u(z)` is not obtained from `α^{q/2}`.
**m13. Local paths.** B (`sigma_neg`), C (`scale`, `exists_harmonicAt_eventuallyEq`) and D (`laplacian_fderiv`) refer to `/data/lean/…/scratch/…`, which is not in the repository. Replace by "see the Lean proof".

### Corrected paper
**m14. Section 6, retained sentence.** After the change to `u^t_{d_j} ≥ 0`, "on the boundary of the shaded region it is positive: On the medians it is positive by assumption" should be "on the boundary of the shaded region it is non-negative, and not identically zero: On the medians it is non-negative by assumption"; the strict inequality in the interior is then the strong maximum principle.
**m15. Section 6, new argument, English.** "it is not negative on the arc of circle" → "it is non-negative on the circular arc"; "which is not on the arc nor on the line" → "which is neither on the arc nor on the line"; "is not an interior point nor a point of the real axis" → "is neither an interior point of `T` nor a point of the real axis". The normal `ν` is hard to distinguish from the Green function `v` of the same proof: use `n`.
**m16. Proof of Theorem 1.** "It exists, and it is unique:" has a reason only for the uniqueness. Proposed: "It exists by Perron's method, and it is unique because the maximum principle holds for bounded functions in …".
**m17. Layout.** The note touches the abstract: add `\medskip`. Red version: no space between struck and new text ("each configurationthe square", "triangle.uᵗ"). The date "first published online 23 April 2014" is lost; the changes of the running head and of the date are not in CHANGES.md. No undefined reference; no other problem in the 21 pages.

## 5. The new argument of Section 6, checked
With `e₁ = (√3/2)τ + (1/2)ν`: `f_τ = -(√3/2)u_ττ - (1/2)u_τν - δy` and `f_ν = -(√3/2)u_τν - (1/2)u_νν + √3δy`; `u_τν = 0` on the median, so `u_νν = 1 + (2/√3)δy` and `f_ν = -1/2 + (2/√3)δy < 0`, as printed. `f > 0` on `x = d/2` (hence at `p` and at `d/2`) and on the closed arc; the evenness in `y` treats the real axis; `ν` points into `T`. So all cases are covered. The second part works with `≥ 0`: the path stays in `Ω_t`, and the inequality is strict on the median because `u` is non-decreasing there and strictly increasing near `p`. The same proof holds for the square lattice, as the notebook says (`f_ν = -1/√2`). Sections 4 and 5: `v(0) = d_ε - c_ε`, `c_ε - d_ε` gives `ε²/4`, and the invariance under the rotation of angle `2π/3` leaves only degrees `0, 3, 6, …`: correct. Section 3: with the grouping, the sum of the errors at `ε = 1/2` is `0.01226 < 0.01313`: correct.

## 6. Docstrings
Those of `Main.lean` and of all modules are true and clear. Optional: in `lemma3_values` add that the printed `1.50670300` is the truncated value.
