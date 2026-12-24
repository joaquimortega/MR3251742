/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Hexagon.Lattice
public import VoltageDrop.Lattice.Pair
public import VoltageDrop.Numerics.Lines
public import VoltageDrop.Numerics.ZetaBounds

/-!
# The lattice sums as rapidly convergent series

The sums `A_4` and `A_6` of (4.22) and (4.23) are written as double sums over the coordinates of the
lattice. The line through the origin gives a value of `ζ`; on each of the other lines the sum is
`Numerics/Lines.hasSum_line_two` or `hasSum_line_three`, whose main term adds up to `ζ(3)` or
`ζ(5)` and whose remainder decays exponentially with the line. See `blueprint/F_numerics.md`.
-/

open Complex Set
open scoped Real

@[expose] public noncomputable section

namespace VoltageDrop

/-! ## The lattice sums as double sums -/

/-- The coordinates of the points of a lattice: `(m, n) ↦ m d + n α d`. -/
def latticeEquiv (d α : ℂ) (hd : d ≠ 0) (hα : 0 < α.im) : ℤ × ℤ ≃ lattice d α :=
  (pair d α hd hα).latticeEquivProd.symm.toEquiv.trans (Equiv.subtypeEquivRight
    (Set.ext_iff.1 (coe_lattice_pair hd hα)))

/-- The point of the lattice with coordinates `(m, n)` is `m d + n α d`. -/
theorem coe_latticeEquiv {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) (p : ℤ × ℤ) :
    (latticeEquiv d α hd hα p : ℂ) = p.1 * d + p.2 * (α * d) :=
  (pair d α hd hα).latticeEquiv_symm_apply p

/-- A sum over the points of a lattice different from the origin, as a sum over the pairs of
integers different from `(0, 0)`. -/
private theorem tsum_lattice_eq {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) (f : ℂ → ℝ) :
    ∑' l : ↥(lattice d α \ {0}), f l =
      ∑' p : ({0}ᶜ : Set (ℤ × ℤ)), f (p.val.1 * d + p.val.2 * (α * d)) := by
  have h0 (p : ℤ × ℤ) : p ∈ ({0}ᶜ : Set (ℤ × ℤ)) ↔ (latticeEquiv d α hd hα p : ℂ) ≠ 0 :=
    not_congr ((pair d α hd hα).latticeEquivProd.symm.map_eq_zero_iff.symm.trans
      ZeroMemClass.coe_eq_zero.symm)
  let e : ({0}ᶜ : Set (ℤ × ℤ)) ≃ ↥(lattice d α \ {0}) :=
    ((latticeEquiv d α hd hα).subtypeEquiv h0).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ lattice d α) (· ≠ 0))
  refine (e.tsum_eq fun l : ↥(lattice d α \ {0}) ↦ f l).symm.trans (tsum_congr fun p ↦ ?_)
  exact congrArg f (coe_latticeEquiv hd hα p)

/-- The double series of the inverse powers `s > 2` of a lattice converges. -/
private theorem summable_pairs {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) {s : ℕ} (hs : 2 < s) :
    Summable fun p : ℤ × ℤ ↦ 1 / ‖(p.1 : ℂ) * d + p.2 * (α * d)‖ ^ s := by
  refine ((latticeEquiv d α hd hα).summable_iff.2
    (summable_inv_norm_sub_pow hd hα 0 hs)).congr fun p ↦ ?_
  rw [Function.comp_apply, coe_latticeEquiv, sub_zero]

/-- `|m + n i|² = m² + n²`. -/
private theorem norm_sq_square (m n : ℤ) :
    ‖(m : ℂ) * 1 + n * (I * 1)‖ ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- The imaginary part of `e^{πi/3}` is positive. -/
theorem exp_pi_div_three_im_pos : 0 < (exp (π / 3 * I)).im := by
  rw [exp_pi_div_three_mul_I]
  simp

/-- The side `d₂` of the triangular lattice is positive. -/
private theorem triSide_pos : 0 < triSide := IsParam.triangular.pos

/-- `|m d₂ + n α d₂|² = d₂² (m² + n² + m n)`, `α = e^{πi/3}`. -/
private theorem norm_sq_triangular (m n : ℤ) :
    ‖(m : ℂ) * triSide + n * (exp (π / 3 * I) * triSide)‖ ^ 2 =
      triSide ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + m * n) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply, exp_pi_div_three_mul_I]
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, ofReal_re, ofReal_im,
    I_re, I_im, div_ofNat_re, div_ofNat_im, one_re, one_im]
  linear_combination ((n : ℝ) ^ 2 * triSide ^ 2 / 4) * h3

/-- `A_4` as a double sum, (4.22). -/
theorem latticeConst_four : latticeConst 4 squareLattice =
    1 / 4 * ∑' p : ({0}ᶜ : Set (ℤ × ℤ)), 1 / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2) ^ 2 := by
  rw [latticeConst, squareLattice,
    tsum_lattice_eq one_ne_zero (by simp) fun z ↦ 1 / ‖z‖ ^ 4]
  congr 2 with p
  rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 by intro x; ring, norm_sq_square]

/-- `A_6` as a double sum, (4.23). -/
theorem latticeConst_six : latticeConst 6 triangularLattice =
    √3 / 16 * ∑' p : ({0}ᶜ : Set (ℤ × ℤ)),
      1 / ((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2 + p.val.1 * p.val.2) ^ 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := (Real.sqrt_pos.2 three_pos).ne'
  have h6 : triSide ^ 6 = 8 / (3 * √3) := by
    rw [show triSide ^ 6 = (triSide ^ 2) ^ 3 by ring, triSide_sq, div_pow,
      show √3 ^ 3 = 3 * √3 by rw [pow_succ, h3]]
    norm_num
  rw [latticeConst, triangularLattice,
    tsum_lattice_eq (ofReal_ne_zero.2 triSide_pos.ne') exp_pi_div_three_im_pos fun z ↦ 1 / ‖z‖ ^ 6,
    show (√3 / 16 : ℝ) = 1 / (6 : ℕ) * (3 * √3 / 8) by push_cast; ring,
    mul_assoc _ (3 * √3 / 8), ← tsum_mul_left (a := 3 * √3 / 8)]
  congr 2 with p
  rw [show ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 by intro x; ring, norm_sq_triangular, mul_pow,
    ← pow_mul, h6]
  field_simp

/-! ## The sums over the lines -/

/-- The sum over `r ≥ 1` in `E₄`, in closed form in `z = ± e^{-2πy}`, `a = 2πy`. -/
def lineTail₂ (z a : ℝ) : ℝ := z / (1 - z) + a * (z / (1 - z) ^ 2)

/-- The sum over `r ≥ 1` in `E₆`, in closed form in `z = ± e^{-2πy}`, `a = 2πy`. -/
def lineTail₃ (z a : ℝ) : ℝ :=
  z / (1 - z) + a * (z / (1 - z) ^ 2) + a ^ 2 / 3 * (z * (1 + z) / (1 - z) ^ 3)

/-- The terms of positive index of a summable even function on `ℤ`. -/
private theorem hasSum_int_even {G : ℤ → ℝ} (hG : Summable G) (he : ∀ n, G (-n) = G n) :
    HasSum (fun n : ℕ ↦ G (n + 1)) ((∑' n, G n - G 0) / 2) := by
  have hs : Summable fun n : ℕ ↦ G (n + 1) :=
    hG.comp_injective (i := fun n : ℕ ↦ (n : ℤ) + 1) fun a b h ↦ by simpa using h
  refine hs.hasSum_iff.2 ?_
  have h := tsum_int_eq_zero_add_two_mul_tsum_pnat he hG
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ G n)] at h
  push_cast at h
  rw [h]
  ring

/-- `∑_{n ∈ ℤ} n^{-k} = 2 ζ(k)` for `k` even. -/
private theorem tsum_int_zeta {k : ℕ} (hk : k ≠ 0) (he : Even k) {s : ℝ}
    (h : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) s) : ∑' n : ℤ, 1 / (n : ℝ) ^ k = 2 * s := by
  have := HasSum.of_nat_of_neg (f := fun n : ℤ ↦ 1 / (n : ℝ) ^ k)
    (by simpa using h) (by simpa [he.neg_pow] using h)
  rw [this.tsum_eq, Int.cast_zero, zero_pow hk, div_zero, sub_zero, two_mul]

/-- `e^{-2π}`. -/
def nomeFour : ℝ := Real.exp (-(2 * π))

/-- `e^{-π√3}`. -/
def nomeSix : ℝ := Real.exp (-(π * √3))

/-- The terms of the part of `A_4` that decays exponentially. -/
def termFour (n : ℕ) : ℝ :=
  π / (2 * ((n : ℝ) + 1) ^ 3) * lineTail₂ (nomeFour ^ (n + 1)) (2 * π * (n + 1))

/-- The terms of the part of `A_6` that decays exponentially. -/
def termSix (n : ℕ) : ℝ :=
  π / (3 * ((n : ℝ) + 1) ^ 5) * lineTail₃ ((-nomeSix) ^ (n + 1)) (π * √3 * (n + 1))

/-- The sum of `|λ|^{-4}` over the line `Re λ = n + 1` of the square lattice. -/
private theorem line_four (n : ℕ) :
    ∑' m : ℤ, 1 / (((n + 1 : ℤ) : ℝ) ^ 2 + (m : ℝ) ^ 2) ^ 2 =
      π / 2 * (1 / ((n : ℝ) + 1) ^ 3) + 2 * termFour n := by
  have hy : (0 : ℝ) < n + 1 := by positivity
  have hz : cexp (2 * π * I * ((0 : ℝ) + ((n + 1 : ℝ) : ℂ) * I)) =
      ((nomeFour ^ (n + 1) : ℝ) : ℂ) := by
    rw [nomeFour, ← Real.exp_natCast_mul, ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (π : ℂ) * (n + 1)) * I_sq
  have h := (hasSum_line_two hy hz).tsum_eq
  simp only [zero_add] at h
  rw [show (∑' m : ℤ, 1 / (((n + 1 : ℤ) : ℝ) ^ 2 + (m : ℝ) ^ 2) ^ 2) =
      ∑' m : ℤ, 1 / ((m : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2) ^ 2 by
    refine tsum_congr fun m ↦ ?_
    push_cast
    rw [add_comm], h, termFour, lineTail₂]
  field_simp

/-- The sum of `(m² + k² + m k)^{-3}` over the line `k = n + 1` of the triangular lattice. -/
private theorem line_six (n : ℕ) :
    ∑' m : ℤ, 1 / ((m : ℝ) ^ 2 + ((n + 1 : ℤ) : ℝ) ^ 2 + m * ((n + 1 : ℤ) : ℝ)) ^ 3 =
      4 * π / (3 * √3) * (1 / ((n : ℝ) + 1) ^ 5) + 8 / √3 * termSix n := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := (Real.sqrt_pos.2 three_pos).ne'
  set x : ℝ := (n + 1) / 2 with hx
  set y : ℝ := √3 * (n + 1) / 2 with hy'
  have hy : 0 < y := by positivity
  have hz : cexp (2 * π * I * ((x : ℂ) + (y : ℂ) * I)) =
      (((-nomeSix) ^ (n + 1) : ℝ) : ℂ) := by
    have e : 2 * π * I * ((x : ℂ) + (y : ℂ) * I) =
        ((n + 1 : ℕ) : ℂ) * (π * I + ((-(π * √3) : ℝ) : ℂ)) := by
      rw [hx, hy']
      push_cast
      linear_combination ((π : ℂ) * (√3 : ℝ) * (n + 1)) * I_sq
    rw [e, Complex.exp_natCast_mul, Complex.exp_add, exp_pi_mul_I, ← ofReal_exp, nomeSix]
    push_cast
    ring
  have h := (hasSum_line_three hy hz).tsum_eq
  rw [show (∑' m : ℤ, 1 / ((m : ℝ) ^ 2 + ((n + 1 : ℤ) : ℝ) ^ 2 + m * ((n + 1 : ℤ) : ℝ)) ^ 3) =
      ∑' m : ℤ, 1 / ((x + m) ^ 2 + y ^ 2) ^ 3 by
    refine tsum_congr fun m ↦ ?_
    congr 2
    rw [hx, hy']
    push_cast
    linear_combination (-((n : ℝ) + 1) ^ 2 / 4) * h3, h, termSix, lineTail₃]
  have ha : 2 * π * y = π * √3 * (n + 1) := by rw [hy']; ring
  have hy5 : y ^ 5 = 9 * √3 * (n + 1) ^ 5 / 32 := by
    rw [hy', div_pow, mul_pow, show √3 ^ 5 = (√3 ^ 2) ^ 2 * √3 by ring, h3]
    ring
  rw [ha, hy5]
  field_simp
  ring

/-- `A_4 = π⁴/180 + (π/4) ζ(3) + ∑_n termFour n`, a rapidly convergent series. -/
theorem hasSum_termFour :
    HasSum termFour
      (latticeConst 4 squareLattice - π ^ 4 / 180 -
        π / 4 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) := by
  set f : ℤ × ℤ → ℝ := fun p ↦ 1 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 with hf
  have hs : Summable f := by
    refine (summable_pairs one_ne_zero (α := I) (by simp) (s := 4) (by norm_num)).congr
      fun p ↦ ?_
    rw [show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 by intro x; ring, norm_sq_square]
  have hA : latticeConst 4 squareLattice = 1 / 4 * ∑' m : ℤ, ∑' n : ℤ, f (m, n) := by
    rw [latticeConst_four, ← hs.tsum_prod]
    congr 1
    exact tsum_subtype_eq_of_support_subset (f := f) (s := {0}ᶜ) fun p hp h ↦
      hp (by rw [show p = 0 from h]; simp [hf])
  set G : ℤ → ℝ := fun m ↦ ∑' n : ℤ, f (m, n) with hG
  have hGs : Summable G := hs.prod
  have hGe (m : ℤ) : G (-m) = G m := by simp [hG, hf]
  have hG0 : G 0 = 2 * (π ^ 4 / 90) := by
    have e : G 0 = ∑' n : ℤ, 1 / (n : ℝ) ^ 4 := by
      refine tsum_congr fun n ↦ ?_
      simp only [hf, Int.cast_zero]
      ring
    rw [e, tsum_int_zeta (by norm_num) (by decide) hasSum_zeta_four]
  have h := (hasSum_int_even hGs hGe).sub
    ((summable_one_div_add_one_pow (k := 3) (by norm_num)).hasSum.mul_left (π / 2))
  have h' := h.div_const 2
  have e : (fun n : ℕ ↦ (G (n + 1) - π / 2 * (1 / ((n : ℝ) + 1) ^ 3)) / 2) = termFour := by
    funext n
    have : G (n + 1) = π / 2 * (1 / ((n : ℝ) + 1) ^ 3) + 2 * termFour n := line_four n
    rw [this]
    ring
  rw [e] at h'
  convert h' using 1
  rw [hA, hG0]
  ring

/-- `A_6 = √3 π⁶/7560 + (π/6) ζ(5) + ∑_n termSix n`, a rapidly convergent series. -/
theorem hasSum_termSix :
    HasSum termSix
      (latticeConst 6 triangularLattice - √3 * π ^ 6 / 7560 -
        π / 6 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) := by
  have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := (Real.sqrt_pos.2 three_pos).ne'
  set f : ℤ × ℤ → ℝ := fun p ↦ 1 / ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 + p.2 * p.1) ^ 3 with hf
  have hs : Summable f := by
    have h := (summable_pairs (ofReal_ne_zero.2 triSide_pos.ne') exp_pi_div_three_im_pos (s := 6)
      (by norm_num)).mul_left (triSide ^ 6)
    refine ((Equiv.prodComm ℤ ℤ).summable_iff.2 h).congr fun p ↦ ?_
    rw [Function.comp_apply, show ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 by intro x; ring,
      show ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 by intro x; ring, norm_sq_triangular, mul_pow,
      mul_one_div, div_mul_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ triSide_pos.ne'))]
    exact (one_div _).symm
  have hA : latticeConst 6 triangularLattice = √3 / 16 * ∑' n : ℤ, ∑' m : ℤ, f (n, m) := by
    rw [latticeConst_six, ← hs.tsum_prod, ← (Equiv.prodComm ℤ ℤ).tsum_eq f]
    congr 1
    exact tsum_subtype_eq_of_support_subset (f := fun p ↦ f (Equiv.prodComm ℤ ℤ p))
      (s := {0}ᶜ) fun p hp h ↦ hp (by rw [show p = 0 from h]; simp [hf])
  set G : ℤ → ℝ := fun n ↦ ∑' m : ℤ, f (n, m)
  have hGs : Summable G := hs.prod
  have hGe (n : ℤ) : G (-n) = G n := by
    refine ((Equiv.neg ℤ).tsum_eq fun m ↦ f (-n, m)).symm.trans (tsum_congr fun m ↦ ?_)
    simp only [hf, Equiv.neg_apply]
    push_cast
    ring
  have hG0 : G 0 = 2 * (π ^ 6 / 945) := by
    have e : G 0 = ∑' n : ℤ, 1 / (n : ℝ) ^ 6 := by
      refine tsum_congr fun n ↦ ?_
      simp only [hf, Int.cast_zero]
      ring
    have h6 : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 6) (π ^ 6 / 945) := by
      convert hasSum_zeta_nat (k := 3) (by norm_num) using 1
      rw [show 2 * 3 = 6 by rfl, bernoulli_six]
      norm_num [Nat.factorial_succ]
      ring
    rw [e, tsum_int_zeta (by norm_num) (by decide) h6]
  have h := (hasSum_int_even hGs hGe).sub
    ((summable_one_div_add_one_pow (k := 5) (by norm_num)).hasSum.mul_left (4 * π / (3 * √3)))
  have h' := h.mul_left (√3 / 8)
  have e : (fun n : ℕ ↦ √3 / 8 * (G (n + 1) - 4 * π / (3 * √3) * (1 / ((n : ℝ) + 1) ^ 5))) =
      termSix := by
    funext n
    have : G (n + 1) = 4 * π / (3 * √3) * (1 / ((n : ℝ) + 1) ^ 5) + 8 / √3 * termSix n :=
      line_six n
    rw [this]
    field_simp
    ring
  rw [e] at h'
  convert h' using 1
  rw [hA, hG0]
  field_simp
  ring

end VoltageDrop
