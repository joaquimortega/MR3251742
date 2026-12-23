/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Defs

/-!
# The square and the triangular lattice

Elementary facts on the lattices of Sections 2 and 4.1. See `blueprint/A_lattice.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d : ℝ} {α : ℂ}

/-! ## General lattices -/

section General

variable {d α : ℂ}

/-- The origin is a point of the lattice. -/
theorem zero_mem_lattice : (0 : ℂ) ∈ lattice d α := by sorry

/-- A lattice is closed under sums. -/
theorem add_mem_lattice {z w : ℂ} (hz : z ∈ lattice d α) (hw : w ∈ lattice d α) :
    z + w ∈ lattice d α := by sorry

/-- A lattice is symmetric. -/
theorem neg_mem_lattice_iff {z : ℂ} : -z ∈ lattice d α ↔ z ∈ lattice d α := by sorry

/-- Translation by a point of the lattice preserves the lattice. -/
theorem add_mem_lattice_iff {z l : ℂ} (hl : l ∈ lattice d α) :
    z + l ∈ lattice d α ↔ z ∈ lattice d α := by sorry

/-- A multiple of a lattice is the lattice with the multiple generator. -/
theorem mul_mem_lattice_mul_iff {c z : ℂ} (hc : c ≠ 0) :
    c * z ∈ lattice (c * d) α ↔ z ∈ lattice d α := by sorry

/-- **Section 4.1.** The lattice is invariant under multiplication by `α` precisely when
`α² = k α + j` for some integers `k` and `j`. -/
theorem forall_mul_mem_lattice_iff (hd : d ≠ 0) :
    (∀ z ∈ lattice d α, α * z ∈ lattice d α) ↔ ∃ k j : ℤ, α ^ 2 = k * α + j := by sorry

/-- **Section 4.1**, corrected: the root of unity `α = e^{2πi/q}`, `q ≥ 3`, satisfies an identity
`α² = k α + j` with integers `k` and `j` precisely when `q` is `3`, `4` or `6`. -/
theorem exists_sq_eq_iff {q : ℕ} (hq : 3 ≤ q) :
    (∃ k j : ℤ, exp (2 * π * I / q) ^ 2 = k * exp (2 * π * I / q) + j) ↔
      q = 3 ∨ q = 4 ∨ q = 6 := by sorry

end General

/-! ## The two lattices of (4.3) -/

/-- The exponent `q` is at least `4`. -/
theorem IsParam.four_le (h : IsParam q d α) : 4 ≤ q := by sorry

/-- The side is positive. -/
theorem IsParam.pos (h : IsParam q d α) : 0 < d := by sorry

/-- The side is at least `1`. -/
theorem IsParam.one_le (h : IsParam q d α) : 1 ≤ d := by sorry

/-- `α = e^{2πi/q}`. -/
theorem IsParam.eq_exp (h : IsParam q d α) : α = exp (2 * π * I / q) := by sorry

/-- `α` is a primitive root of unity of order `q`. -/
theorem IsParam.isPrimitiveRoot (h : IsParam q d α) : IsPrimitiveRoot α q := by sorry

/-- `α` has modulus `1`. -/
theorem IsParam.norm_eq_one (h : IsParam q d α) : ‖α‖ = 1 := by sorry

/-- `α` is in the upper half-plane. -/
theorem IsParam.im_pos (h : IsParam q d α) : 0 < α.im := by sorry

/-- The cells of the two lattices have area `1`. -/
theorem IsParam.sq_mul_im (h : IsParam q d α) : d ^ 2 * α.im = 1 := by sorry

/-- `α² - 1 = 2 i (Im α) α`. For the triangular lattice this is the identity `α² - 1 = √3 i α` of
the proof of Lemma 1. -/
theorem IsParam.sq_sub_one (h : IsParam q d α) : α ^ 2 - 1 = 2 * I * α.im * α := by sorry

/-- The first identity of (4.10). -/
theorem IsParam.sum_inv_pow (h : IsParam q d α) :
    ∑ k ∈ Finset.range q, (α ^ k)⁻¹ = 0 := by sorry

/-- The second identity of (4.10). -/
theorem IsParam.sum_inv_pow_two_mul (h : IsParam q d α) :
    ∑ k ∈ Finset.range q, (α ^ (2 * k))⁻¹ = 0 := by sorry

/-- The two lattices are invariant under multiplication by `α`. -/
theorem IsParam.mul_mem_iff (h : IsParam q d α) {z : ℂ} :
    α * z ∈ lattice d α ↔ z ∈ lattice d α := by sorry

/-- The two lattices are invariant under conjugation. -/
theorem IsParam.conj_mem_iff (h : IsParam q d α) {z : ℂ} :
    conj z ∈ lattice d α ↔ z ∈ lattice d α := by sorry

/-- The points of the lattice different from the origin have modulus at least `d`. -/
theorem IsParam.le_norm (h : IsParam q d α) {l : ℂ} (hl : l ∈ lattice d α) (h0 : l ≠ 0) :
    d ≤ ‖l‖ := by sorry

/-- Every point of the plane is at distance at most `d` from the lattice. -/
theorem IsParam.exists_norm_sub_le (h : IsParam q d α) (z : ℂ) :
    ∃ l ∈ lattice d α, ‖z - l‖ ≤ d := by sorry

/-- A bounded set contains finitely many points of the lattice. -/
theorem IsParam.finite_inter_closedBall (h : IsParam q d α) (R : ℝ) :
    (lattice d α ∩ closedBall 0 R).Finite := by sorry

/-- The sums `∑ |λ - a|^{-s}`, `s > 2`, over a lattice converge. -/
theorem IsParam.summable_inv_norm_sub_pow (h : IsParam q d α) (a : ℂ) {s : ℕ} (hs : 2 < s) :
    Summable fun l : lattice d α ↦ 1 / ‖(l : ℂ) - a‖ ^ s := by sorry

/-! ## The centres -/

/-- The point `(d / 2)(1 + i tan (π / q))`: the centre `b_s = (1 + i) / 2` of a square of the square
lattice, or the centre `b_t = e^{πi/6} d / √3` of a triangle of the triangular lattice. -/
def center (q : ℕ) (d : ℝ) : ℂ := d / 2 * (1 + Real.tan (π / q) * I)

/-- The centre of the square. -/
theorem center_four : center 4 1 = (1 + I) / 2 := by sorry

/-- The centre of the triangle. -/
theorem center_six : center 6 d = 1 / √3 * exp (π / 6 * I) * d := by sorry

/-- `|b_s|² = 1 / 2`. -/
theorem norm_center_four_sq : ‖center 4 1‖ ^ 2 = 1 / 2 := by sorry

/-- `|b_t|² = 2 / (3√3)`. -/
theorem norm_center_six_sq : ‖center 6 triSide‖ ^ 2 = 2 / (3 * √3) := by sorry

/-- The centre is not a point of the lattice. -/
theorem IsParam.center_notMem (h : IsParam q d α) : center q d ∉ lattice d α := by sorry

/-- The conjugate of the centre is `α⁻¹` times the centre. -/
theorem IsParam.mul_conj_center (h : IsParam q d α) :
    α * conj (center q d) = center q d := by sorry

/-- Twice the centre of a square is a point of the lattice. -/
theorem two_mul_center_four_mem : 2 * center 4 1 ∈ squareLattice := by sorry

/-- Three times the centre of a triangle is a point of the lattice. -/
theorem three_mul_center_six_mem : 3 * center 6 triSide ∈ triangularLattice := by sorry

end VoltageDrop
