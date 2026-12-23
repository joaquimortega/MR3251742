/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Lattice.Pair
public import VoltageDrop.Numerics.Lines
public import VoltageDrop.Numerics.ZetaBounds
public import VoltageDrop.Numerics.HexLines

/-!
# Numerical values of the lattice sums

The values (4.22) and (4.23), and a bound for the constant of the hexagonal arrangement. The
sums over the lines of the lattice are computed with the Lipschitz formula. See
`blueprint/F_numerics.md`.

## Implementation notes

The exponentially small parts of the sums over the lines are summed in closed form in
`z = e^{2πiτ}`, which is real on the lines used (`Numerics/Lines`). The bounds of `ζ(3)` and `ζ(5)`
are in `Numerics/ZetaBounds`, those of the lines of the hexagonal arrangement in
`Numerics/HexLines`.

NOTEBOOK: the paper says that `A_4 = 1.50670300` is correct to eight decimal places; this is the
truncated value (`1.5067030099…`), the rounded one is `1.50670301`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

/-! ## The lattice sums as double sums -/

/-- A sum over the points of a lattice different from the origin, as a sum over pairs of
integers. -/
private theorem tsum_lattice_eq {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) (f : ℂ → ℝ) :
    ∑' l : ↥(lattice d α \ {0}), f l =
      ∑' p : ({0}ᶜ : Set (ℤ × ℤ)), f (p.val.1 * d + p.val.2 * (α * d)) := by
  have hinj {a b : ℤ × ℤ} (h : (a.1 : ℂ) * d + a.2 * (α * d) = b.1 * d + b.2 * (α * d)) :
      a = b := by
    have h' : (a.1 : ℂ) + a.2 * α = b.1 + b.2 * α :=
      mul_right_cancel₀ hd (by linear_combination h)
    have hi : (a.2 : ℝ) * α.im = b.2 * α.im := by simpa using congrArg Complex.im h'
    have h2 : a.2 = b.2 := by exact_mod_cast mul_right_cancel₀ hα.ne' hi
    rw [h2] at h'
    exact Prod.ext (by exact_mod_cast add_right_cancel h') h2
  have h0 (p : ℤ × ℤ) : (p.1 : ℂ) * d + p.2 * (α * d) = 0 ↔ p = 0 :=
    ⟨fun h ↦ hinj (by simpa using h), fun h ↦ by simp [h]⟩
  let e : ({0}ᶜ : Set (ℤ × ℤ)) → ↥(lattice d α \ {0}) := fun p ↦
    ⟨p.val.1 * d + p.val.2 * (α * d), ⟨p.val.1, p.val.2, rfl⟩, fun h ↦ p.property ((h0 _).1 h)⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · rintro ⟨z, ⟨m, n, rfl⟩, hz⟩
      exact ⟨⟨(m, n), fun h ↦ hz ((h0 _).2 h)⟩, rfl⟩
  exact ((Equiv.ofBijective e he).tsum_eq fun l : ↥(lattice d α \ {0}) ↦ f l).symm

/-- The double series of the inverse powers of a lattice converges. -/
private theorem summable_pairs {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) {s : ℕ} (hs : 2 < s) :
    Summable fun p : ℤ × ℤ ↦ 1 / ‖(p.1 : ℂ) * d + p.2 * (α * d)‖ ^ s := by
  have h := summable_inv_norm_sub_pow hd hα 0 hs
  simp only [sub_zero] at h
  refine h.comp_injective (i := fun p : ℤ × ℤ ↦
    (⟨p.1 * d + p.2 * (α * d), p.1, p.2, rfl⟩ : lattice d α)) fun a b hab ↦ ?_
  have h' : (a.1 : ℂ) + a.2 * α = b.1 + b.2 * α :=
    mul_right_cancel₀ hd (by linear_combination congrArg Subtype.val hab)
  have hi : (a.2 : ℝ) * α.im = b.2 * α.im := by simpa using congrArg Complex.im h'
  have h2 : a.2 = b.2 := by exact_mod_cast mul_right_cancel₀ hα.ne' hi
  rw [h2] at h'
  exact Prod.ext (by exact_mod_cast add_right_cancel h') h2

private theorem norm_sq_square (m n : ℤ) :
    ‖(m : ℂ) * 1 + n * (I * 1)‖ ^ 2 = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private theorem exp_pi_div_three :
    exp (π / 3 * I) = (1 / 2 : ℝ) + (√3 / 2 : ℝ) * I := by
  rw [show (π : ℂ) / 3 = ((π / 3 : ℝ) : ℂ) by push_cast; rfl, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]

private theorem exp_pi_div_three_im : 0 < (exp (π / 3 * I)).im := by
  rw [exp_pi_div_three]
  simp

private theorem triSide_pos : 0 < triSide := by unfold triSide; positivity

private theorem triSide_sq : triSide ^ 2 = 2 / √3 := by
  have h : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  rw [triSide, div_pow, Real.sq_sqrt zero_le_two, h]

private theorem norm_sq_triangular (m n : ℤ) :
    ‖(m : ℂ) * triSide + n * (exp (π / 3 * I) * triSide)‖ ^ 2 =
      triSide ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2 + m * n) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply, exp_pi_div_three]
  simp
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
    tsum_lattice_eq (ofReal_ne_zero.2 triSide_pos.ne') exp_pi_div_three_im fun z ↦ 1 / ‖z‖ ^ 6,
    show (√3 / 16 : ℝ) = 1 / (6 : ℕ) * (3 * √3 / 8) by push_cast; ring,
    mul_assoc _ (3 * √3 / 8), ← tsum_mul_left (a := 3 * √3 / 8)]
  congr 2 with p
  rw [show ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 by intro x; ring, norm_sq_triangular, mul_pow,
    ← pow_mul, h6]
  field_simp

/-! ## The sums over the lines -/

/-- The sum over `r ≥ 1` in `E₄`. -/
private def lineTail₂ (z a : ℝ) : ℝ := z / (1 - z) + a * (z / (1 - z) ^ 2)

/-- The sum over `r ≥ 1` in `E₆`. -/
private def lineTail₃ (z a : ℝ) : ℝ :=
  z / (1 - z) + a * (z / (1 - z) ^ 2) + a ^ 2 / 3 * (z * (1 + z) / (1 - z) ^ 3)

/-- The sum over `ℤ` of an even function. -/
private theorem hasSum_int_even {G : ℤ → ℝ} (hG : Summable G) (he : ∀ n, G (-n) = G n) :
    HasSum (fun n : ℕ ↦ G (n + 1)) ((∑' n, G n - G 0) / 2) := by
  have hs : Summable fun n : ℕ ↦ G (n + 1) :=
    hG.comp_injective (i := fun n : ℕ ↦ (n : ℤ) + 1) fun a b h ↦ by simpa using h
  have h := (HasSum.of_nat_of_neg_add_one (f := G)
    (HasSum.zero_add (f := fun n : ℕ ↦ G n) (by exact_mod_cast hs.hasSum))
    (hs.hasSum.congr_fun fun n ↦ he (n + 1))).tsum_eq
  refine hs.hasSum_iff.2 ?_
  rw [h, Nat.cast_zero]
  push_cast
  ring

private theorem summable_zeta {k : ℕ} (hk : 1 < k) :
    Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ k := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 hk)
  simpa using h

private theorem tsum_int_zeta {k : ℕ} (hk : 1 < k) (he : Even k) {s : ℝ}
    (h : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) s) : ∑' n : ℤ, 1 / (n : ℝ) ^ k = 2 * s := by
  have h1 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ k) s := by
    have := (hasSum_nat_add_iff' 1).2 h
    simpa [zero_pow (show k ≠ 0 by lia)] using this
  have := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ 1 / (n : ℝ) ^ k) (by simpa using h)
    (by
      refine h1.congr_fun fun n ↦ ?_
      push_cast
      rw [he.neg_pow])
  rw [this.tsum_eq, two_mul]

/-- `e^{-2π}`. -/
private def nomeFour : ℝ := Real.exp (-(2 * π))

/-- `e^{-π√3}`. -/
private def nomeSix : ℝ := Real.exp (-(π * √3))

/-- The part of `A_4` that decays exponentially. -/
private def termFour (n : ℕ) : ℝ :=
  π / (2 * ((n : ℝ) + 1) ^ 3) * lineTail₂ (nomeFour ^ (n + 1)) (2 * π * (n + 1))

/-- The part of `A_6` that decays exponentially. -/
private def termSix (n : ℕ) : ℝ :=
  π / (3 * ((n : ℝ) + 1) ^ 5) * lineTail₃ ((-nomeSix) ^ (n + 1)) (π * √3 * (n + 1))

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

/-- `A_4` as a rapidly convergent series. -/
private theorem hasSum_termFour :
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
    ((summable_zeta (k := 3) (by norm_num)).hasSum.mul_left (π / 2))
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

/-- `A_6` as a rapidly convergent series. -/
private theorem hasSum_termSix :
    HasSum termSix
      (latticeConst 6 triangularLattice - √3 * π ^ 6 / 7560 -
        π / 6 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) := by
  have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := (Real.sqrt_pos.2 three_pos).ne'
  set f : ℤ × ℤ → ℝ := fun p ↦ 1 / ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 + p.2 * p.1) ^ 3 with hf
  have hs : Summable f := by
    have h := (summable_pairs (ofReal_ne_zero.2 triSide_pos.ne') exp_pi_div_three_im (s := 6)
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
      have h := hasSum_zeta_nat (k := 3) (by norm_num)
      have hb : bernoulli 6 = 1 / 42 := by
        rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
        have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
        rw [bernoulli'_def]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
          bernoulli'_two, bernoulli'_three, bernoulli'_four, h5]
        norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial_succ]
      convert h using 1
      rw [hb]
      norm_num [Nat.factorial_succ]
      ring
    rw [e, tsum_int_zeta (by norm_num) (by decide) h6]
  have h := (hasSum_int_even hGs hGe).sub
    ((summable_zeta (k := 5) (by norm_num)).hasSum.mul_left (4 * π / (3 * √3)))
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

/-! ## Numerical bounds -/

private theorem pi_mem : π ∈ Icc (3.14159265358979 : ℝ) 3.14159265358980 :=
  ⟨le_trans (by norm_num) Real.pi_gt_d20.le, Real.pi_lt_d20.le.trans (by norm_num)⟩

private theorem sqrt_three_mem : √3 ∈ Icc (1.73205080756887 : ℝ) 1.73205080756888 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

/-- Bounds of `e^{-8x}` from the Taylor polynomials of `e^x`. -/
private theorem exp_neg_eight_mem {x xl xh l h : ℝ} (h1 : xl ≤ x) (h2 : x ≤ xh) (h0 : 0 ≤ xl)
    (h3 : xh ≤ 1) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hlo : l * (∑ m ∈ Finset.range 18, xh ^ m / m.factorial +
      xh ^ 18 * 19 / ((18 : ℕ).factorial * 18)) ^ 8 ≤ 1)
    (hhi : 1 ≤ h * (∑ m ∈ Finset.range 18, xl ^ m / m.factorial) ^ 8) :
    Real.exp (-(8 * x)) ∈ Icc l h := by
  have e : Real.exp (-(8 * x)) * Real.exp x ^ 8 = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  have a : Real.exp x ≤ ∑ m ∈ Finset.range 18, xh ^ m / m.factorial +
      xh ^ 18 * 19 / ((18 : ℕ).factorial * 18) :=
    (Real.exp_le_exp.2 h2).trans ((Real.exp_bound' (h0.trans (h1.trans h2)) h3
      (n := 18) (by norm_num)).trans_eq (by norm_num))
  have b : ∑ m ∈ Finset.range 18, xl ^ m / m.factorial ≤ Real.exp x :=
    (Real.sum_le_exp_of_nonneg h0 18).trans (Real.exp_le_exp.2 h1)
  have hb0 : 0 ≤ ∑ m ∈ Finset.range 18, xl ^ m / (m.factorial : ℝ) :=
    Finset.sum_nonneg fun m _ ↦ by positivity
  have hp : 0 < Real.exp x ^ 8 := by positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ hp
    rw [e]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le a 8) hl).trans hlo
  · refine le_of_mul_le_mul_right ?_ hp
    rw [e]
    exact hhi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 b 8) hh)

private theorem nomeFour_mem : nomeFour ∈ Icc (0.001867442731707 : ℝ) 0.001867442731709 := by
  have h := pi_mem
  rw [nomeFour, show 2 * π = 8 * (π / 4) by ring]
  refine exp_neg_eight_mem (xl := 3.14159265358979 / 4) (xh := 3.14159265358980 / 4)
    (by linarith [h.1]) (by linarith [h.2]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem nomeSix_mem : nomeSix ∈ Icc (0.004333420509982 : ℝ) 0.004333420509984 := by
  have h := pi_mem
  have h3 := sqrt_three_mem
  rw [nomeSix, show π * √3 = 8 * (π * √3 / 8) by ring]
  have l : (3.14159265358979 * 1.73205080756887 : ℝ) ≤ π * √3 :=
    mul_le_mul h.1 h3.1 (by norm_num) Real.pi_pos.le
  have u : π * √3 ≤ 3.14159265358980 * 1.73205080756888 :=
    mul_le_mul h.2 h3.2 (Real.sqrt_nonneg _) (by norm_num)
  refine exp_neg_eight_mem (xl := 3.14159265358979 * 1.73205080756887 / 8)
    (xh := 3.14159265358980 * 1.73205080756888 / 8)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial_succ]

/-- The sum `E₆` at a negative argument `z = -u`, with the sign changed. -/
private def negTail (u a : ℝ) : ℝ :=
  u / (1 + u) + a * (u / (1 + u) ^ 2) + a ^ 2 / 3 * (u * (1 - u) / (1 + u) ^ 3)

private theorem lineTail₃_neg (u a : ℝ) : lineTail₃ (-u) a = -negTail u a := by
  unfold lineTail₃ negTail
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

private theorem lineTail₂_mem {z a zl zh al ah : ℝ} (hz : z ∈ Icc zl zh) (ha : a ∈ Icc al ah)
    (h0 : 0 ≤ zl) (h1 : zh < 1) (ha0 : 0 ≤ al) :
    lineTail₂ z a ∈ Icc (lineTail₂ zl al) (lineTail₂ zh ah) := by
  have key {x y b c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) (hb : 0 ≤ b) (hbc : b ≤ c) :
      lineTail₂ x b ≤ lineTail₂ y c := by
    have : 0 < 1 - y := sub_pos.2 hy
    have : 0 ≤ y := hx.trans hxy
    have : 0 ≤ c := hb.trans hbc
    have : 0 ≤ 1 - x := by linarith
    unfold lineTail₂
    gcongr
  exact ⟨key h0 hz.1 (hz.2.trans_lt h1) ha0 ha.1,
    key (h0.trans hz.1) hz.2 h1 (ha0.trans ha.1) ha.2⟩

private theorem lineTail₃_mem {z a zl zh al ah : ℝ} (hz : z ∈ Icc zl zh) (ha : a ∈ Icc al ah)
    (h0 : 0 ≤ zl) (h1 : zh < 1) (ha0 : 0 ≤ al) :
    lineTail₃ z a ∈ Icc (lineTail₃ zl al) (lineTail₃ zh ah) := by
  have key {x y b c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) (hb : 0 ≤ b) (hbc : b ≤ c) :
      lineTail₃ x b ≤ lineTail₃ y c := by
    have : 0 < 1 - y := sub_pos.2 hy
    have : 0 ≤ y := hx.trans hxy
    have : 0 ≤ c := hb.trans hbc
    have : 0 ≤ 1 - x := by linarith
    unfold lineTail₃
    gcongr
  exact ⟨key h0 hz.1 (hz.2.trans_lt h1) ha0 ha.1,
    key (h0.trans hz.1) hz.2 h1 (ha0.trans ha.1) ha.2⟩

private theorem negTail_mem {u a ul uh al ah : ℝ} (hu : u ∈ Icc ul uh) (ha : a ∈ Icc al ah)
    (h0 : 0 ≤ ul) (h1 : uh ≤ 1) (ha0 : 0 ≤ al) :
    negTail u a ∈ Icc
      (ul / (1 + uh) + al * (ul / (1 + uh) ^ 2) + al ^ 2 / 3 * (ul * (1 - uh) / (1 + uh) ^ 3))
      (uh / (1 + ul) + ah * (uh / (1 + ul) ^ 2) +
        ah ^ 2 / 3 * (uh * (1 - ul) / (1 + ul) ^ 3)) := by
  have hu0 : 0 ≤ u := h0.trans hu.1
  have huh : 0 ≤ uh := hu0.trans hu.2
  have : 0 ≤ a := ha0.trans ha.1
  have : 0 ≤ ah := this.trans ha.2
  have : 0 ≤ 1 - uh := sub_nonneg.2 h1
  have : 0 ≤ 1 - u := by linarith [hu.2]
  have : 0 ≤ 1 - ul := by linarith [hu.1]
  obtain ⟨u1, u2⟩ := hu
  obtain ⟨a1, a2⟩ := ha
  unfold negTail
  constructor <;> gcongr

private theorem termFour_mem (n : ℕ) {zl zh l h : ℝ}
    (hz : nomeFour ^ (n + 1) ∈ Icc zl zh) (h0 : 0 ≤ zl) (h1 : zh < 1)
    (hl : l ≤ 3.14159265358979 / (2 * ((n : ℝ) + 1) ^ 3) *
      lineTail₂ zl (2 * 3.14159265358979 * (n + 1)))
    (hh : 3.14159265358980 / (2 * ((n : ℝ) + 1) ^ 3) *
      lineTail₂ zh (2 * 3.14159265358980 * (n + 1)) ≤ h) :
    termFour n ∈ Icc l h := by
  have p := pi_mem
  have hn : (0 : ℝ) < n + 1 := by positivity
  have ha : 2 * π * (n + 1) ∈ Icc (2 * 3.14159265358979 * ((n : ℝ) + 1))
      (2 * 3.14159265358980 * (n + 1)) :=
    ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.1 zero_le_two) hn.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.2 zero_le_two) hn.le⟩
  have hm := lineTail₂_mem hz ha h0 h1 (by positivity)
  have : 0 ≤ zh := h0.trans (hz.1.trans hz.2)
  have m0 : 0 ≤ lineTail₂ zl (2 * 3.14159265358979 * ((n : ℝ) + 1)) := by
    have : 0 < 1 - zl := sub_pos.2 ((hz.1.trans hz.2).trans_lt h1)
    unfold lineTail₂
    positivity
  unfold termFour
  constructor
  · exact hl.trans (mul_le_mul (div_le_div_of_nonneg_right p.1 (by positivity)) hm.1 m0
      (div_nonneg Real.pi_pos.le (by positivity)))
  · exact (mul_le_mul (div_le_div_of_nonneg_right p.2 (by positivity)) hm.2 (m0.trans hm.1)
      (div_nonneg (by norm_num) (by positivity))).trans hh

private theorem termFour_nonneg (n : ℕ) : 0 ≤ termFour n := by
  have h1 : nomeFour < 1 := nomeFour_mem.2.trans_lt (by norm_num)
  have h0 : 0 < nomeFour := Real.exp_pos _
  have : 0 < 1 - nomeFour ^ (n + 1) := sub_pos.2 (pow_lt_one₀ h0.le h1 n.succ_ne_zero)
  unfold termFour lineTail₂
  positivity

/-- The terms of `A_4` from the fourth on. -/
private theorem termFour_le (n : ℕ) : termFour (n + 3) ≤ 0.65 * nomeFour ^ (n + 4) := by
  have p := pi_mem
  have w := nomeFour_mem
  have w0 : 0 ≤ nomeFour := (Real.exp_pos _).le
  set u : ℝ := nomeFour ^ (n + 4)
  have u0 : 0 ≤ u := pow_nonneg w0 _
  have u1 : u ≤ 0.0000000001 :=
    (pow_le_pow_of_le_one w0 (w.2.trans (by norm_num)) (by lia : 4 ≤ n + 4)).trans
      ((pow_le_pow_left₀ w0 w.2 4).trans (by norm_num))
  set m : ℝ := (n : ℝ) + 4 with hm
  have m4 : 4 ≤ m := by rw [hm]; exact le_add_of_nonneg_left n.cast_nonneg
  have e : termFour (n + 3) = π / (2 * m ^ 3) * lineTail₂ u (2 * π * m) := by
    have : ((n + 3 : ℕ) : ℝ) + 1 = m := by rw [hm]; push_cast; ring
    rw [termFour, this]
  have hT : lineTail₂ u (2 * π * m) ≤ u * (1 + 2 * π * m) / (1 - 0.0000000001) ^ 2 := by
    have h1 : (0 : ℝ) < 1 - u := by linarith
    have h2 : u / (1 - u) ≤ u / (1 - u) ^ 2 :=
      div_le_div_of_nonneg_left u0 (by positivity) (by nlinarith)
    have h3 : u / (1 - u) ^ 2 ≤ u / (1 - 0.0000000001) ^ 2 :=
      div_le_div_of_nonneg_left u0 (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    have h4 : (0 : ℝ) ≤ 1 + 2 * π * m := by positivity
    calc lineTail₂ u (2 * π * m) ≤ (1 + 2 * π * m) * (u / (1 - u) ^ 2) := by
          rw [lineTail₂, add_mul, one_mul]; exact add_le_add h2 le_rfl
      _ ≤ (1 + 2 * π * m) * (u / (1 - 0.0000000001) ^ 2) := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring
  have hc : π / (2 * m ^ 3) * (1 + 2 * π * m) ≤ 0.649 := by
    have h1 : 1 + 2 * π * m ≤ 6.54 * m := by nlinarith [p.2]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 : π * (1 + 2 * π * m) ≤ 3.1416 * (6.54 * m) :=
      mul_le_mul (p.2.trans (by norm_num)) h1 (by positivity) (by norm_num)
    nlinarith [mul_le_mul m4 m4 (by norm_num) (by linarith : (0 : ℝ) ≤ m)]
  rw [e]
  refine (mul_le_mul_of_nonneg_left hT (by positivity)).trans ?_
  rw [show π / (2 * m ^ 3) * (u * (1 + 2 * π * m) / (1 - 0.0000000001) ^ 2) =
    π / (2 * m ^ 3) * (1 + 2 * π * m) * u / (1 - 0.0000000001) ^ 2 by ring,
    div_le_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_right hc u0).trans ?_
  nlinarith

/-- The terms of `A_6` from the fourth on. -/
private theorem abs_termSix_le (n : ℕ) : |termSix (n + 3)| ≤ 0.2 * nomeSix ^ (n + 4) := by
  have p := pi_mem
  have s3 := sqrt_three_mem
  have w := nomeSix_mem
  have w0 : 0 ≤ nomeSix := (Real.exp_pos _).le
  set u : ℝ := nomeSix ^ (n + 4) with hu
  have u0 : 0 ≤ u := pow_nonneg w0 _
  have u1 : u ≤ 0.000000001 :=
    (pow_le_pow_of_le_one w0 (w.2.trans (by norm_num)) (by lia : 4 ≤ n + 4)).trans
      ((pow_le_pow_left₀ w0 w.2 4).trans (by norm_num))
  set m : ℝ := (n : ℝ) + 4 with hm
  have m4 : 4 ≤ m := by rw [hm]; exact le_add_of_nonneg_left n.cast_nonneg
  set a : ℝ := π * √3 * m
  have a0 : 0 ≤ a := by positivity
  have a1 : a ≤ 5.45 * m := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact (mul_le_mul p.2 s3.2 (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
  have e : termSix (n + 3) = π / (3 * m ^ 5) * lineTail₃ ((-nomeSix) ^ (n + 4)) a := by
    have : ((n + 3 : ℕ) : ℝ) + 1 = m := by rw [hm]; push_cast; ring
    rw [termSix, this]
  have habs : |lineTail₃ ((-nomeSix) ^ (n + 4)) a| ≤ lineTail₃ u a := by
    have h1 : (0 : ℝ) < 1 - u := by linarith
    rcases neg_one_pow_eq_or ℝ (n + 4) with h | h
    · rw [neg_pow, h, one_mul, ← hu, abs_of_nonneg]
      unfold lineTail₃
      positivity
    · rw [neg_pow, h, neg_one_mul, ← hu, lineTail₃_neg, abs_neg, abs_of_nonneg]
      · have h2 : u / (1 + u) ≤ u / (1 - u) := div_le_div_of_nonneg_left u0 h1 (by linarith)
        have h3 : u / (1 + u) ^ 2 ≤ u / (1 - u) ^ 2 :=
          div_le_div_of_nonneg_left u0 (by positivity)
            (pow_le_pow_left₀ h1.le (by linarith) 2)
        have h4 : u * (1 - u) / (1 + u) ^ 3 ≤ u * (1 + u) / (1 - u) ^ 3 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) u0)
            (by positivity) (pow_le_pow_left₀ h1.le (by linarith) 3)
        unfold negTail lineTail₃
        exact add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_left h3 a0))
          (mul_le_mul_of_nonneg_left h4 (by positivity))
      · unfold negTail
        have : 0 ≤ 1 - u := h1.le
        positivity
  have hT : lineTail₃ u a ≤ u * (1 + a + a ^ 2 / 3) * (1 + 0.000000001) /
      (1 - 0.000000001) ^ 3 := by
    have : (0 : ℝ) < 1 - u := by linarith
    refine (lineTail₃_mem (z := u) (a := a) (zh := 0.000000001) ⟨le_rfl, u1⟩
      ⟨le_rfl, le_rfl⟩ u0 (by norm_num) a0).1.trans ?_
    have h2 : u / (1 - u) ≤ u * (1 + 0.000000001) / (1 - 0.000000001) ^ 3 :=
      div_le_div₀ (by positivity) (le_mul_of_one_le_right u0 (by norm_num)) (by norm_num)
        ((pow_le_of_le_one (by norm_num) (by norm_num) three_ne_zero).trans (by linarith))
    have h3 : u / (1 - u) ^ 2 ≤ u * (1 + 0.000000001) / (1 - 0.000000001) ^ 3 :=
      div_le_div₀ (by positivity) (le_mul_of_one_le_right u0 (by norm_num)) (by norm_num)
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 2 ≤ 3)).trans
          (pow_le_pow_left₀ (by norm_num) (by linarith) 2))
    have h4 : u * (1 + u) / (1 - u) ^ 3 ≤ u * (1 + 0.000000001) / (1 - 0.000000001) ^ 3 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) u0) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
    refine (add_le_add (add_le_add h2 (mul_le_mul_of_nonneg_left h3 a0))
      (mul_le_mul_of_nonneg_left h4 (by positivity))).trans_eq ?_
    ring
  have hc : π / (3 * m ^ 5) * (1 + a + a ^ 2 / 3) ≤ 0.19 := by
    have h1 : 1 + a + a ^ 2 / 3 ≤ 11.35 * m ^ 2 := by
      have := pow_le_pow_left₀ a0 a1 2
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 : π * (1 + a + a ^ 2 / 3) ≤ 3.1416 * (11.35 * m ^ 2) :=
      mul_le_mul (p.2.trans (by norm_num)) h1 (by positivity) (by norm_num)
    have h3 : 64 * m ^ 2 ≤ m ^ 5 := by
      rw [show m ^ 5 = m ^ 3 * m ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) m4 3)) (sq_nonneg _)
    nlinarith [sq_nonneg m]
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ π / (3 * m ^ 5))]
  refine (mul_le_mul_of_nonneg_left (habs.trans hT) (by positivity)).trans ?_
  rw [show π / (3 * m ^ 5) * (u * (1 + a + a ^ 2 / 3) * (1 + 0.000000001) /
      (1 - 0.000000001) ^ 3) = π / (3 * m ^ 5) * (1 + a + a ^ 2 / 3) *
      (u * (1 + 0.000000001) / (1 - 0.000000001) ^ 3) by ring]
  refine (mul_le_mul_of_nonneg_right hc (div_nonneg (by positivity) (by norm_num))).trans ?_
  rw [show (0.19 : ℝ) * (u * (1 + 0.000000001) / (1 - 0.000000001) ^ 3) =
    0.19 * (1 + 0.000000001) / (1 - 0.000000001) ^ 3 * u by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) u0

/-- The first eight decimal places of `A_4` in (4.22) are correct (the value is
`1.5067030099…`). -/
theorem latticeConst_four_mem :
    latticeConst 4 squareLattice ∈ Ioo (1.50670300 : ℝ) 1.50670301 := by
  have p := pi_mem
  have w := nomeFour_mem
  have w0 : 0 ≤ nomeFour := (Real.exp_pos _).le
  have hz (n : ℕ) : nomeFour ^ (n + 1) ∈
      Icc ((0.001867442731707 : ℝ) ^ (n + 1)) (0.001867442731709 ^ (n + 1)) :=
    ⟨pow_le_pow_left₀ (by norm_num) w.1 _, pow_le_pow_left₀ w0 w.2 _⟩
  have t0 : termFour 0 ∈ Icc (0.021438812025 : ℝ) 0.021438812026 :=
    termFour_mem 0 (hz 0) (by norm_num) (by norm_num) (by norm_num [lineTail₂])
      (by norm_num [lineTail₂])
  have t1 : termFour 1 ∈ Icc (0.000009289472840 : ℝ) 0.000009289472841 :=
    termFour_mem 1 (hz 1) (by norm_num) (by norm_num) (by norm_num [lineTail₂])
      (by norm_num [lineTail₂])
  have t2 : termFour 2 ∈ Icc (0.0000000075205 : ℝ) 0.0000000075206 :=
    termFour_mem 2 (hz 2) (by norm_num) (by norm_num) (by norm_num [lineTail₂])
      (by norm_num [lineTail₂])
  have hs := hasSum_termFour
  have hsum := hs.summable.sum_add_tsum_nat_add 3
  rw [hs.tsum_eq] at hsum
  have tail0 : 0 ≤ ∑' n, termFour (n + 3) := tsum_nonneg fun n ↦ termFour_nonneg _
  have tail1 : ∑' n, termFour (n + 3) ≤ 0.000000000009 := by
    have hg : HasSum (fun n : ℕ ↦ 0.65 * nomeFour ^ 4 * nomeFour ^ n)
        (0.65 * nomeFour ^ 4 * (1 - nomeFour)⁻¹) :=
      (hasSum_geometric_of_lt_one w0 (w.2.trans_lt (by norm_num))).mul_left _
    refine (Summable.tsum_le_tsum (fun n ↦ (termFour_le n).trans_eq (by ring))
      ((summable_nat_add_iff 3).2 hs.summable) hg.summable).trans ?_
    rw [hg.tsum_eq]
    have h1 : (1 - nomeFour)⁻¹ ≤ (1 - 0.001867442731709)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [w.2])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0 w.2 4) (by norm_num)) h1
      (inv_nonneg.2 (by linarith [w.2])) (by norm_num)).trans (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have z := zeta_three_mem
  have z0 : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := le_trans (by norm_num) z.1
  have l1 : (3.14159265358979 : ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) p.1 4
  have u1 : π ^ 4 ≤ (3.14159265358980 : ℝ) ^ 4 := pow_le_pow_left₀ Real.pi_pos.le p.2 4
  have l2 : (3.14159265358979 : ℝ) * 1.202056902 ≤ π * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
    mul_le_mul p.1 z.1 (by norm_num) Real.pi_pos.le
  have u2 : π * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 ≤ 3.14159265358980 * 1.202056903161 :=
    mul_le_mul p.2 z.2 z0 (by norm_num)
  norm_num only at l1 u1 l2 u2
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2]

/-- The value (4.23) of `A_6` is correct to eight decimal places. -/
theorem abs_latticeConst_six_sub_lt :
    |latticeConst 6 triangularLattice - 0.69020942| < 5 / 10 ^ 9 := by
  have p := pi_mem
  have s3 := sqrt_three_mem
  have w := nomeSix_mem
  have w0 : 0 ≤ nomeSix := (Real.exp_pos _).le
  have hz (k : ℕ) : nomeSix ^ k ∈
      Icc ((0.004333420509982 : ℝ) ^ k) (0.004333420509984 ^ k) :=
    ⟨pow_le_pow_left₀ (by norm_num) w.1 _, pow_le_pow_left₀ w0 w.2 _⟩
  have ha (k : ℝ) (hk : 0 ≤ k) : π * √3 * k ∈
      Icc (3.14159265358979 * 1.73205080756887 * k)
        (3.14159265358980 * 1.73205080756888 * k) :=
    ⟨mul_le_mul_of_nonneg_right (mul_le_mul p.1 s3.1 (by norm_num) Real.pi_pos.le) hk,
      mul_le_mul_of_nonneg_right (mul_le_mul p.2 s3.2 (Real.sqrt_nonneg _) (by norm_num)) hk⟩
  have hc (k : ℝ) (hk : 0 < k) : π / (3 * k ^ 5) ∈
      Icc (3.14159265358979 / (3 * k ^ 5)) (3.14159265358980 / (3 * k ^ 5)) :=
    ⟨div_le_div_of_nonneg_right p.1 (by positivity),
      div_le_div_of_nonneg_right p.2 (by positivity)⟩
  have t0 : termSix 0 ∈ Icc (-0.07301744019 : ℝ) (-0.07301744018) := by
    have e : termSix 0 = -(π / (3 * 1 ^ 5) * negTail (nomeSix ^ 1) (π * √3 * 1)) := by
      rw [termSix, Nat.cast_zero, zero_add, zero_add, pow_one, pow_one, lineTail₃_neg, mul_neg]
    have h := negTail_mem (hz 1) (ha 1 zero_le_one) (by norm_num) (by norm_num) (by norm_num)
    have c := hc 1 one_pos
    have l := mul_le_mul c.1 h.1 (by norm_num) (div_nonneg Real.pi_pos.le (by norm_num))
    have u := mul_le_mul c.2 h.2 (le_trans (by norm_num) h.1) (by norm_num)
    rw [e]
    exact ⟨neg_le_neg (u.trans (by norm_num)), neg_le_neg (le_trans (by norm_num) l)⟩
  have t1 : termSix 1 ∈ Icc (0.00003156488974 : ℝ) 0.00003156488975 := by
    have e : termSix 1 = π / (3 * 2 ^ 5) * lineTail₃ (nomeSix ^ 2) (π * √3 * 2) := by
      rw [termSix, Nat.cast_one, one_add_one_eq_two, neg_sq]
    have h := lineTail₃_mem (hz 2) (ha 2 zero_le_two) (by norm_num) (by norm_num) (by norm_num)
    have c := hc 2 two_pos
    have l := mul_le_mul c.1 h.1 (by norm_num [lineTail₃])
      (div_nonneg Real.pi_pos.le (by norm_num))
    have u := mul_le_mul c.2 h.2 (le_trans (by norm_num [lineTail₃]) h.1) (by norm_num)
    rw [e]
    exact ⟨le_trans (by norm_num [lineTail₃]) l, u.trans (by norm_num [lineTail₃])⟩
  have t2 : termSix 2 ∈ Icc (-0.000000037226 : ℝ) (-0.000000037222) := by
    have e : termSix 2 = -(π / (3 * 3 ^ 5) * negTail (nomeSix ^ 3) (π * √3 * 3)) := by
      rw [termSix, Nat.cast_two, two_add_one_eq_three, show 2 + 1 = 3 by rfl,
        Odd.neg_pow (by decide), lineTail₃_neg, mul_neg]
    have h := negTail_mem (hz 3) (ha 3 (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    have c := hc 3 three_pos
    have l := mul_le_mul c.1 h.1 (by norm_num) (div_nonneg Real.pi_pos.le (by norm_num))
    have u := mul_le_mul c.2 h.2 (le_trans (by norm_num) h.1) (by norm_num)
    rw [e]
    exact ⟨neg_le_neg (u.trans (by norm_num)), neg_le_neg (le_trans (by norm_num) l)⟩
  have hs := hasSum_termSix
  have hsum := hs.summable.sum_add_tsum_nat_add 3
  rw [hs.tsum_eq] at hsum
  have tail : |∑' n, termSix (n + 3)| ≤ 0.0000000001 := by
    have hg : HasSum (fun n : ℕ ↦ 0.2 * nomeSix ^ 4 * nomeSix ^ n)
        (0.2 * nomeSix ^ 4 * (1 - nomeSix)⁻¹) :=
      (hasSum_geometric_of_lt_one w0 (w.2.trans_lt (by norm_num))).mul_left _
    have hb := tsum_of_norm_bounded (f := fun n ↦ termSix (n + 3)) hg fun n ↦
      (abs_termSix_le n).trans_eq (by ring)
    refine (Real.norm_eq_abs _ ▸ hb).trans ?_
    have h1 : (1 - nomeSix)⁻¹ ≤ (1 - 0.004333420509984)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [w.2])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0 w.2 4) (by norm_num)) h1
      (inv_nonneg.2 (by linarith [w.2])) (by norm_num)).trans (by norm_num)
  obtain ⟨tl, tu⟩ := abs_le.1 tail
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have z := zeta_five_mem
  have z0 : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 := le_trans (by norm_num) z.1
  have l1 : (1.73205080756887 : ℝ) * 3.14159265358979 ^ 6 ≤ √3 * π ^ 6 :=
    mul_le_mul s3.1 (pow_le_pow_left₀ (by norm_num) p.1 6) (by norm_num) (Real.sqrt_nonneg _)
  have u1 : √3 * π ^ 6 ≤ (1.73205080756888 : ℝ) * 3.14159265358980 ^ 6 :=
    mul_le_mul s3.2 (pow_le_pow_left₀ Real.pi_pos.le p.2 6) (by positivity) (by norm_num)
  have l2 : (3.14159265358979 : ℝ) * 1.036927755137 ≤ π * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 :=
    mul_le_mul p.1 z.1 (by norm_num) Real.pi_pos.le
  have u2 : π * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 ≤ 3.14159265358980 * 1.036927755148 :=
    mul_le_mul p.2 z.2 z0 (by norm_num)
  norm_num only at l1 u1 l2 u2
  rw [abs_sub_lt_iff]
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2]

/-! ## The constant of the hexagonal arrangement -/

private theorem hexSide_pos : 0 < hexSide := by unfold hexSide; positivity

private theorem le_hexSide_pow : (0.675 : ℝ) ≤ hexSide ^ 3 := by
  have h4 : hexSide ^ 4 = 16 / 27 := by
    have h : ((27 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 27 := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    rw [hexSide, div_pow, h]
    norm_num
  refine (pow_le_pow_iff_left₀ (by norm_num) (pow_nonneg hexSide_pos.le 3)
    (by norm_num : 4 ≠ 0)).1 ?_
  rw [← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul, h4]
  norm_num

/-- The terms of the sum, with `(m, n)` the coordinates of a point of the lattice `R`. -/
private def hexTerm (p : ℤ × ℤ) : ℝ := invCube |3 * (p.1 : ℝ) / 2 - 1| (√3 * (p.2 + p.1 / 2))

private theorem norm_hex_sub (m n : ℤ) :
    ‖(m : ℂ) * (√3 * hexSide * exp (π / 6 * I)) +
        n * (exp (π / 3 * I) * (√3 * hexSide * exp (π / 6 * I))) - hexSide‖ =
      hexSide * √(|3 * (m : ℝ) / 2 - 1| ^ 2 + (√3 * (n + m / 2)) ^ 2) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast h3
  have e6 : exp (π / 6 * I) = (√3 / 2 : ℝ) + (1 / 2 : ℝ) * I := by
    rw [show (π : ℂ) / 6 = ((π / 6 : ℝ) : ℂ) by push_cast; rfl, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have eI : exp (π / 3 * I) * exp (π / 6 * I) = I := by
    rw [← Complex.exp_add, show (π : ℂ) / 3 * I + π / 6 * I = π / 2 * I by ring, exp_mul_I,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two, one_mul, zero_add]
  have e : (m : ℂ) * (√3 * hexSide * exp (π / 6 * I)) +
      n * (exp (π / 3 * I) * (√3 * hexSide * exp (π / 6 * I))) - hexSide =
      (hexSide : ℂ) * (((3 * (m : ℝ) / 2 - 1 : ℝ) : ℂ) + ((√3 * (n + m / 2) : ℝ) : ℂ) * I) := by
    rw [show exp (π / 3 * I) * (√3 * hexSide * exp (π / 6 * I)) = √3 * hexSide * I by
      linear_combination (√3 : ℂ) * hexSide * eI, e6]
    push_cast
    linear_combination ((m : ℂ) * hexSide / 2) * h3'
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hexSide_pos.le,
    Complex.norm_add_mul_I, sq_abs]

/-- The sum over the line number `m`. -/
private theorem tsum_hexLine (m : ℤ) :
    (Even m → ∑' n : ℤ, hexTerm (m, n) = ∑' k : ℤ, invCube |3 * (m : ℝ) / 2 - 1| (√3 * k)) ∧
      (Odd m → ∑' n : ℤ, hexTerm (m, n) =
        ∑' k : ℤ, invCube |3 * (m : ℝ) / 2 - 1| (√3 * (k + 1 / 2))) := by
  constructor
  · rintro ⟨j, hj⟩
    refine Eq.trans (tsum_congr fun n ↦ ?_)
      ((Equiv.addRight j).tsum_eq fun k : ℤ ↦ invCube |3 * (m : ℝ) / 2 - 1| (√3 * k))
    simp only [hexTerm, Equiv.coe_addRight]
    congr 2
    rw [hj]
    push_cast
    ring
  · rintro ⟨j, hj⟩
    refine Eq.trans (tsum_congr fun n ↦ ?_)
      ((Equiv.addRight j).tsum_eq fun k : ℤ ↦ invCube |3 * (m : ℝ) / 2 - 1| (√3 * (k + 1 / 2)))
    simp only [hexTerm, Equiv.coe_addRight]
    congr 2
    rw [hj]
    push_cast
    ring

private theorem tsum_hexLine_le (m : ℤ) {y : ℝ} (hy : |3 * (m : ℝ) / 2 - 1| = y) (h0 : 0 < y) :
    ∑' n : ℤ, hexTerm (m, n) ≤ 1 / y ^ 3 + 2 / √3 / y ^ 2 := by
  rcases Int.even_or_odd m with h | h
  · rw [(tsum_hexLine m).1 h, hy]
    exact (tsum_line_le h0).1
  · rw [(tsum_hexLine m).2 h, hy]
    exact (tsum_line_le h0).2

/-- The telescoping bound of the sum over the lines at distances `y₀ + 3j/2`. -/
private theorem tsum_far_le {f : ℕ → ℝ} {y₀ : ℝ} (h0 : 2 ≤ y₀) (hf0 : ∀ j, 0 ≤ f j)
    (hf : ∀ j : ℕ, f j ≤ 1 / (y₀ + 3 / 2 * j) ^ 3 + 2 / √3 / (y₀ + 3 / 2 * j) ^ 2) :
    ∑' j, f j ≤ 1 / 3 / (y₀ - 3 / 4) ^ 2 + 2 / √3 * (2 / 3) / (y₀ - 3 / 4) := by
  set B : ℝ → ℝ := fun y ↦ 1 / 3 / (y - 3 / 4) ^ 2 + 2 / √3 * (2 / 3) / (y - 3 / 4) with hB
  have hB0 {y : ℝ} (hy : 2 ≤ y) : 0 ≤ B y := by
    have : 0 < y - 3 / 4 := by linarith
    simp only [hB]
    positivity
  have hstep {y : ℝ} (hy : 2 ≤ y) :
      1 / y ^ 3 + 2 / √3 / y ^ 2 ≤ B y - B (y + 3 / 2) := by
    have h1 : 0 < y - 3 / 4 := by linarith
    have h2 : 0 < y + 3 / 4 := by linarith
    have h3 : 0 < y := by linarith
    have e : B y - B (y + 3 / 2) = y / ((y - 3 / 4) * (y + 3 / 4)) ^ 2 +
        2 / √3 / ((y - 3 / 4) * (y + 3 / 4)) := by
      simp only [hB]
      obtain ⟨z, rfl⟩ : ∃ z, y = z + 3 / 4 := ⟨y - 3 / 4, by ring⟩
      rw [show z + 3 / 4 + 3 / 2 - 3 / 4 = z + 3 / 2 by ring,
        show z + 3 / 4 + 3 / 4 = z + 3 / 2 by ring, add_sub_cancel_right] at *
      have := h1.ne'
      have := h2.ne'
      have : √3 ≠ 0 := (Real.sqrt_pos.2 three_pos).ne'
      field_simp
      ring
    have hle : (y - 3 / 4) * (y + 3 / 4) ≤ y ^ 2 := by nlinarith
    have hpos : 0 < (y - 3 / 4) * (y + 3 / 4) := mul_pos h1 h2
    rw [e]
    refine add_le_add ?_ (div_le_div_of_nonneg_left (by positivity) hpos hle)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show y * y ^ 3 = (y ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ hpos.le hle 2
  have hy (j : ℕ) : 2 ≤ y₀ + 3 / 2 * j :=
    h0.trans (le_add_of_nonneg_right (by positivity))
  refine Real.tsum_le_of_sum_range_le hf0 fun n ↦ ?_
  have h : ∑ j ∈ Finset.range n, f j ≤
      ∑ j ∈ Finset.range n, (B (y₀ + 3 / 2 * j) - B (y₀ + 3 / 2 * (j + 1 : ℕ))) := by
    refine Finset.sum_le_sum fun j _ ↦ (hf j).trans ((hstep (hy j)).trans_eq ?_)
    rw [show y₀ + 3 / 2 * (j : ℝ) + 3 / 2 = y₀ + 3 / 2 * (j + 1 : ℕ) by push_cast; ring]
  rw [Finset.sum_range_sub' fun j : ℕ ↦ B (y₀ + 3 / 2 * j), Nat.cast_zero, mul_zero,
    add_zero] at h
  exact h.trans (sub_le_self _ (hB0 (hy n)))

private theorem tsum_hexTerm_le (hs : Summable hexTerm) : ∑' p, hexTerm p ≤ 5.0625 := by
  set L : ℤ → ℝ := fun m ↦ ∑' n : ℤ, hexTerm (m, n) with hL
  have hLs : Summable L := hs.prod
  have hL0 (m : ℤ) : 0 ≤ L m := tsum_nonneg fun n ↦ by unfold hexTerm invCube; positivity
  have h0 : L 0 ≤ 1.406 := by
    have e : |3 * ((0 : ℤ) : ℝ) / 2 - 1| = 1 := by norm_num
    simp only [hL]
    rw [(tsum_hexLine 0).1 (by decide), e]
    exact tsum_line_one
  have h1 : L 1 ≤ 2.192 := by
    have e : |3 * ((1 : ℤ) : ℝ) / 2 - 1| = 1 / 2 := by norm_num
    simp only [hL]
    rw [(tsum_hexLine 1).2 (by decide), e]
    exact tsum_line_oneHalf
  have hp : Summable fun n : ℕ ↦ L n := hLs.comp_injective Nat.cast_injective
  have hm : Summable fun n : ℕ ↦ L (-(n + 1 : ℤ)) :=
    hLs.comp_injective (i := fun n : ℕ ↦ -(n + 1 : ℤ)) fun a b h ↦ by simpa using h
  have hpos : ∑' j : ℕ, L ((j + 2 : ℕ) : ℤ) ≤
      1 / 3 / (2 - 3 / 4) ^ 2 + 2 / √3 * (2 / 3) / (2 - 3 / 4) := by
    refine tsum_far_le le_rfl (fun j ↦ hL0 _) fun j ↦
      tsum_hexLine_le _ ?_ (by positivity)
    rw [abs_of_nonneg] <;> push_cast <;> linarith [j.cast_nonneg (α := ℝ)]
  have hneg : ∑' j : ℕ, L (-(j + 1 : ℤ)) ≤
      1 / 3 / (5 / 2 - 3 / 4) ^ 2 + 2 / √3 * (2 / 3) / (5 / 2 - 3 / 4) := by
    refine tsum_far_le (by norm_num) (fun j ↦ hL0 _) fun j ↦
      tsum_hexLine_le _ ?_ (by positivity)
    rw [abs_of_nonpos] <;> push_cast <;> linarith [j.cast_nonneg (α := ℝ)]
  have hsplit : ∑' p, hexTerm p =
      L 0 + L 1 + ∑' j : ℕ, L ((j + 2 : ℕ) : ℤ) + ∑' j : ℕ, L (-(j + 1 : ℤ)) := by
    rw [hs.tsum_prod, tsum_of_nat_of_neg_add_one hp hm, ← hp.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have h3 : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h23 : 2 / √3 ≤ 1.1548 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have e1 : 2 / √3 * (2 / 3) / (2 - 3 / 4) = 2 / √3 * (8 / 15) := by ring
  have e2 : 2 / √3 * (2 / 3) / (5 / 2 - 3 / 4) = 2 / √3 * (8 / 21) := by ring
  rw [e1] at hpos
  rw [e2] at hneg
  norm_num only at hpos hneg h23
  rw [hsplit]
  linarith

/-- A bound for the constant of the cubic error term in the hexagonal arrangement (its value is
`2.1988…`). -/
theorem hexCubicConst_le : hexCubicConst ≤ 5 / 2 := by
  set d : ℂ := √3 * hexSide * exp (π / 6 * I) with hd'
  set α : ℂ := exp (π / 3 * I)
  have hs0 := hexSide_pos
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero
    (ofReal_ne_zero.2 (Real.sqrt_pos.2 three_pos).ne') (ofReal_ne_zero.2 hs0.ne'))
    (Complex.exp_ne_zero _)
  have hα : 0 < α.im := exp_pi_div_three_im
  let e : ℤ × ℤ → lattice d α := fun p ↦ ⟨p.1 * d + p.2 * (α * d), p.1, p.2, rfl⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b hab
      have h' : (a.1 : ℂ) + a.2 * α = b.1 + b.2 * α :=
        mul_right_cancel₀ hd (by linear_combination congrArg Subtype.val hab)
      have hi : (a.2 : ℝ) * α.im = b.2 * α.im := by simpa using congrArg Complex.im h'
      have h2 : a.2 = b.2 := by exact_mod_cast mul_right_cancel₀ hα.ne' hi
      rw [h2] at h'
      exact Prod.ext (by exact_mod_cast add_right_cancel h') h2
    · rintro ⟨z, m, n, rfl⟩
      exact ⟨(m, n), rfl⟩
  set E := Equiv.ofBijective e he
  have hterm (p : ℤ × ℤ) :
      1 / ‖(E p : ℂ) - hexSide‖ ^ 3 = (hexSide ^ 3)⁻¹ * hexTerm p := by
    change 1 / ‖(p.1 : ℂ) * d + p.2 * (α * d) - hexSide‖ ^ 3 = _
    rw [hd', norm_hex_sub, mul_pow, hexTerm, invCube]
    ring
  have hsum : Summable hexTerm := by
    have h := E.summable_iff.2 (summable_inv_norm_sub_pow hd hα hexSide (s := 3) (by norm_num))
    refine (h.mul_left (hexSide ^ 3)).congr fun p ↦ ?_
    rw [Function.comp_apply, hterm, mul_inv_cancel_left₀ (pow_ne_zero _ hs0.ne')]
  have heq : hexCubicConst = 1 / 3 * ((hexSide ^ 3)⁻¹ * ∑' p, hexTerm p) := by
    change 1 / 3 * ∑' l : lattice d α, 1 / ‖(l : ℂ) - hexSide‖ ^ 3 = _
    rw [← E.tsum_eq, tsum_congr hterm, tsum_mul_left]
  have h := tsum_hexTerm_le hsum
  have h3 := le_hexSide_pow
  have h' : (hexSide ^ 3)⁻¹ * ∑' p, hexTerm p ≤ 15 / 2 := by
    rw [inv_mul_le_iff₀ (pow_pos hs0 3)]
    linarith
  rw [heq]
  linarith

end VoltageDrop
