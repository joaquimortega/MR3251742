/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Sigma.Basic

/-!
# Lemma 1, Lemma 2 and the periodic function `h`

Sections 4.3 and 4.4 of the paper. The values `η₁ = ζ(d/2)` and `η₃ = ζ(α d/2)` are computed as in
the paper, from Legendre's identity and from the invariance of the lattice under multiplication by
`α`. See `blueprint/B_sigma.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d : ℝ} {α : ℂ}

/-- **Identity (4.11)**: `η₁ = 2 / d + S`. -/
theorem IsParam.zeta_first (h : IsParam q d α) :
    zeta (lattice d α) (d / 2) = 2 / d +
      1 / q * ∑' l : ↥(lattice d α \ {0}), ∑ k ∈ Finset.range q, 1 / (d / 2 - α ^ k * l) := by
  sorry

/-- **Identity (4.12)**: `η₃ = (2 / d + S) / α`. -/
theorem IsParam.zeta_second (h : IsParam q d α) :
    zeta (lattice d α) (α * d / 2) = (2 / d +
      1 / q * ∑' l : ↥(lattice d α \ {0}), ∑ k ∈ Finset.range q, 1 / (d / 2 - α ^ k * l)) *
        (1 / α) := by sorry

/-- **Identity (4.14)** for `η₁`, after the simplification `α² - 1 = 2 i (Im α) α` and
`d² Im α = 1`. -/
theorem IsParam.zeta_first_eq (h : IsParam q d α) :
    zeta (lattice d α) (d / 2) = π * d / 2 := by sorry

/-- **Identity (4.14)** for `η₃`. -/
theorem IsParam.zeta_second_eq (h : IsParam q d α) :
    zeta (lattice d α) (α * d / 2) = π * d / 2 * conj α := by sorry

/-- **The quasi-periodicity (4.17).** -/
theorem IsParam.sigma_add (h : IsParam q d α) (z : ℂ) (m n : ℤ) :
    sigma (lattice d α) (z + (m * d + n * (α * d))) =
      (-1) ^ (m + n + m * n) *
        exp (π * conj (m * d + n * (α * d)) * z + π / 2 * ‖(m * d + n * (α * d) : ℂ)‖ ^ 2) *
        sigma (lattice d α) z := by sorry

/-- The modulus of (4.17). -/
theorem IsParam.norm_sigma_add (h : IsParam q d α) (z : ℂ) {l : ℂ} (hl : l ∈ lattice d α) :
    ‖sigma (lattice d α) (z + l)‖ =
      Real.exp (π / 2 * (‖z + l‖ ^ 2 - ‖z‖ ^ 2)) * ‖sigma (lattice d α) z‖ := by sorry

/-- Multiplication by `α`. -/
theorem IsParam.sigma_mul (h : IsParam q d α) (z : ℂ) :
    sigma (lattice d α) (α * z) = α * sigma (lattice d α) z := by sorry

/-- Conjugation. -/
theorem IsParam.sigma_conj (h : IsParam q d α) (z : ℂ) :
    sigma (lattice d α) (conj z) = conj (sigma (lattice d α) z) := by sorry

/-- **Identity (4.20).** -/
theorem IsParam.sigma_pow_mul_conj (h : IsParam q d α) (k : ℕ) (z : ℂ) :
    sigma (lattice d α) (α ^ (2 * k) * conj z) =
      α ^ (2 * k) * conj (sigma (lattice d α) z) := by sorry

/-! ## The function `h` -/

/-- **Lemma 2**: `h` is periodic. -/
theorem IsParam.potential_add (h : IsParam q d α) {z l : ℂ} (hz : z ∉ lattice d α)
    (hl : l ∈ lattice d α) : potential (lattice d α) (z + l) = potential (lattice d α) z := by sorry

/-- **Lemma 2**, identity (4.19): `h` is invariant under the reflections in the sides. -/
theorem IsParam.potential_pow_mul_conj (h : IsParam q d α) (k : ℕ) (z : ℂ) :
    potential (lattice d α) (α ^ (2 * k) * conj z) = potential (lattice d α) z := by sorry

/-- `h` is invariant under multiplication by `α`. -/
theorem IsParam.potential_mul (h : IsParam q d α) (z : ℂ) :
    potential (lattice d α) (α * z) = potential (lattice d α) z := by sorry

/-- `h` is invariant under conjugation. -/
theorem IsParam.potential_conj (h : IsParam q d α) (z : ℂ) :
    potential (lattice d α) (conj z) = potential (lattice d α) z := by sorry

/-- `h` is even. -/
theorem IsParam.potential_neg (h : IsParam q d α) (z : ℂ) :
    potential (lattice d α) (-z) = potential (lattice d α) z := by sorry

/-- `h` is smooth outside the lattice. -/
theorem IsParam.contDiffAt_potential (h : IsParam q d α) {z : ℂ} (hz : z ∉ lattice d α) :
    ContDiffAt ℝ 2 (potential (lattice d α)) z := by sorry

/-- `Δh = 1` outside the lattice. -/
theorem IsParam.laplacian_potential (h : IsParam q d α) {z : ℂ} (hz : z ∉ lattice d α) :
    Δ (potential (lattice d α)) z = 1 := by sorry

/-- `h` is bounded at a positive distance from the lattice. -/
theorem IsParam.exists_abs_potential_le (h : IsParam q d α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ z : ℂ, (∀ l ∈ lattice d α, ε ≤ ‖z - l‖) →
      |potential (lattice d α) z| ≤ C := by sorry

end VoltageDrop
