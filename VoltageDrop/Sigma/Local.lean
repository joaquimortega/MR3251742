/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Sigma.Periodic

/-!
# The `σ`-function near the origin and near the centre of a triangle

Lemma 3 of the paper and, by the same method, the behaviour of `h` near the centre of a triangle,
which Section 5 uses. See `blueprint/B_sigma.md`.

## Implementation notes

In (4.24) the product is reindexed by `λ ↦ α^k λ` inside `z ∏'`, instead of multiplying the values
`σ(α^{-k} z)`. In (4.25) the logarithm is taken of the `q`-th power of `σ`. The finitely many
points of the lattice that are considered together in the sharper estimates are given by their
integer coordinates (`exists_square_nearest`, `exists_triangle_nearest`).
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d : ℝ} {α : ℂ}

/-- `∏ (1 - ζ^k w) = 1 - w^n` over the `n`-th roots of unity. -/
private theorem prod_one_sub_pow_mul {ζ : ℂ} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (w : ℂ) : ∏ k ∈ Finset.range n, (1 - ζ ^ k * w) = 1 - w ^ n := by
  have hinj : Set.InjOn (ζ ^ ·) (Finset.range n : Set ℕ) := hζ.injOn_pow
  have himage : (Finset.range n).image (ζ ^ ·) = Polynomial.nthRootsFinset n (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Polynomial.mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injOn hinj, Finset.card_range]
  have h := hζ.pow_sub_pow_eq_prod_sub_mul 1 w hn
  rw [one_pow, ← himage, Finset.prod_image hinj] at h
  exact h.symm

/-- The canonical product of `σ` over all the points of the lattice. -/
private theorem hasProd_sigma {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) (z : ℂ) :
    ∃ P, HasProd (fun l : lattice d α ↦
      (1 - z / l) * exp (z / l + z ^ 2 / (2 * (l : ℂ) ^ 2))) P ∧
      sigma (lattice d α) z = z * P := by
  obtain ⟨L, hL⟩ : ∃ L : PeriodPair, (L.lattice : Set ℂ) = lattice d α :=
    ⟨_, coe_lattice_pair hd hα⟩
  rw [← hL, sigma_coe_lattice, PeriodPair.weierstrassSigma_def]
  refine ⟨_, (L.hasProdLocallyUniformlyOn_weierstrassFactor_two_div.hasProd
    (Set.mem_univ z)).congr_fun fun l ↦ ?_, rfl⟩
  rw [weierstrassFactor_eq_mul_exp_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  congr 2
  push_cast
  ring

/-- The logarithm of the modulus of an absolutely convergent product `∏ (1 - u)`. -/
private theorem log_norm_of_hasProd_one_sub {ι : Type*} {u : ι → ℂ} {Q : ℂ}
    (hu : Summable fun i ↦ ‖u i‖) (hQ : HasProd (fun i ↦ 1 - u i) Q) (hQ0 : Q ≠ 0) :
    ∑' i, Real.log ‖1 - u i‖ = Real.log ‖Q‖ := by
  have hne : ∀ i, 1 - u i ≠ 0 := fun i h0 ↦
    hQ0 (hQ.unique (hasProd_zero_of_exists_eq_zero ⟨i, h0⟩))
  have hu' : Summable fun i ↦ ‖-u i‖ := by simpa only [norm_neg] using hu
  have hlog := hu'.summable_log_norm_one_add
  simp only [← sub_eq_add_neg] at hlog
  rw [← hQ.tprod_eq, hQ.multipliable.norm_tprod,
    ← Real.rexp_tsum_eq_tprod (fun i ↦ norm_pos_iff.2 (hne i)) hlog, Real.log_exp]

/-- **Identity (4.24).** -/
theorem IsParam.sigma_pow (h : IsParam q d α) (z : ℂ) :
    sigma (lattice d α) z ^ q =
      z ^ q * ∏' l : ↥(lattice d α \ {0}), (1 - z ^ q / (l : ℂ) ^ q) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hα : α ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)
  set f : ℂ → ℂ := fun l ↦ (1 - z / l) * exp (z / l + z ^ 2 / (2 * l ^ 2)) with hf
  obtain ⟨P, hP, -⟩ := hasProd_sigma hd h.im_pos z
  have hm : Multipliable fun l : ↥(lattice d α \ {0}) ↦ f l := by
    have hi := Set.inclusion_injective (Set.sdiff_subset : lattice d α \ {0} ⊆ lattice d α)
    refine ((hi.hasProd_iff fun x hx ↦ ?_).2 hP).multipliable
    have h0 : (x : ℂ) = 0 := by
      by_contra h0
      exact hx ⟨⟨x, x.property, h0⟩, rfl⟩
    simp [h0]
  have hrot : ∀ k : ℕ, ∃ e : ↥(lattice d α \ {0}) ≃ ↥(lattice d α \ {0}),
      ∀ l, (e l : ℂ) = α ^ k * l := by
    intro k
    have hmem : ∀ w : ℂ, α ^ k * w ∈ lattice d α ↔ w ∈ lattice d α := by
      intro w
      induction k with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, h.mul_mem_iff, ih]
    exact ⟨(Equiv.mulLeft₀ (α ^ k) (pow_ne_zero k hα)).subtypeEquiv fun w ↦
      and_congr (hmem w).symm (by simp [hα]), fun l ↦ rfl⟩
  choose e he using hrot
  have hmk : ∀ k, Multipliable fun l : ↥(lattice d α \ {0}) ↦ f (α ^ k * l) := fun k ↦ by
    simp_rw [← he]
    exact (e k).multipliable_iff.2 hm
  have hk : ∀ k, ∏' l : ↥(lattice d α \ {0}), f (α ^ k * l) =
      ∏' l : ↥(lattice d α \ {0}), f l := fun k ↦ by
    simp_rw [← he]
    exact (e k).tprod_eq fun l ↦ f l
  have hprod : ∀ l : ℂ, ∏ k ∈ Finset.range q, f (α ^ k * l) = 1 - z ^ q / l ^ q := by
    intro l
    have h1 : ∑ k ∈ Finset.range q, z / (α ^ k * l) = 0 := by
      simp_rw [div_eq_mul_inv, mul_inv, mul_comm (α ^ _)⁻¹, ← mul_assoc, ← Finset.mul_sum,
        h.sum_inv_pow, mul_zero]
    have h2 : ∑ k ∈ Finset.range q, z ^ 2 / (2 * (α ^ k * l) ^ 2) = 0 := by
      have : ∀ k, z ^ 2 / (2 * (α ^ k * l) ^ 2) = z ^ 2 / (2 * l ^ 2) * (α ^ (2 * k))⁻¹ := by
        intro k
        rw [mul_pow, ← pow_mul, mul_comm k 2, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv,
          mul_inv]
        ring
      simp_rw [this, ← Finset.mul_sum, h.sum_inv_pow_two_mul, mul_zero]
    simp only [hf]
    rw [Finset.prod_mul_distrib, ← exp_sum, Finset.sum_add_distrib, h1, h2, add_zero, exp_zero,
      mul_one, ← div_pow, ← prod_one_sub_pow_mul h.isPrimitiveRoot.inv
        (by have := h.four_le; omega) (z / l)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have key : (∏' l : ↥(lattice d α \ {0}), f l) ^ q =
      ∏' l : ↥(lattice d α \ {0}), (1 - z ^ q / (l : ℂ) ^ q) := by
    rw [← tprod_congr fun l : ↥(lattice d α \ {0}) ↦ hprod l,
      Multipliable.tprod_finsetProd fun k _ ↦ hmk k]
    simp [hk]
  rw [sigma, mul_pow, key]

/-- **Identity (4.25).** -/
theorem IsParam.log_norm_sigma (h : IsParam q d α) {z : ℂ} (hz : z ∉ lattice d α) :
    Real.log ‖sigma (lattice d α) z‖ = Real.log ‖z‖ +
      1 / q * ∑' l : ↥(lattice d α \ {0}), Real.log ‖1 - z ^ q / (l : ℂ) ^ q‖ := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hq := h.four_le
  have hα : α ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)
  have hne : ∀ l : ↥(lattice d α \ {0}), 1 - z ^ q / (l : ℂ) ^ q ≠ 0 := by
    intro l h0
    rw [← div_pow, ← prod_one_sub_pow_mul h.isPrimitiveRoot.inv (by omega),
      Finset.prod_eq_zero_iff] at h0
    obtain ⟨k, -, hk⟩ := h0
    have hl : (l : ℂ) ≠ 0 := l.property.2
    have hzl : z = α ^ k * l := by
      rw [sub_eq_zero, inv_pow] at hk
      field_simp at hk
      linear_combination -hk
    have hmem : ∀ n : ℕ, α ^ n * (l : ℂ) ∈ lattice d α := by
      intro n
      induction n with
      | zero => simpa using l.property.1
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact h.mul_mem_iff.2 ih
    exact hz (hzl ▸ hmem k)
  have hsum : Summable fun l : ↥(lattice d α \ {0}) ↦ ‖-(z ^ q / (l : ℂ) ^ q)‖ := by
    have := ((summable_inv_norm_sub_pow hd h.im_pos 0 (s := q) (by omega)).comp_injective
      (Set.inclusion_injective (Set.sdiff_subset : lattice d α \ {0} ⊆ _))).mul_left (‖z‖ ^ q)
    refine this.congr fun l ↦ ?_
    simp [div_eq_mul_inv]
  have hlog := hsum.summable_log_norm_one_add
  have hmul := multipliable_one_add_of_summable hsum
  simp only [← sub_eq_add_neg] at hlog hmul
  have hnorm : ‖∏' l : ↥(lattice d α \ {0}), (1 - z ^ q / (l : ℂ) ^ q)‖ =
      Real.exp (∑' l : ↥(lattice d α \ {0}), Real.log ‖1 - z ^ q / (l : ℂ) ^ q‖) := by
    rw [Real.rexp_tsum_eq_tprod (fun l ↦ norm_pos_iff.2 (hne l)) hlog, hmul.norm_tprod]
  have h0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ zero_mem_lattice)
  have := congrArg (fun x ↦ Real.log ‖x‖) (h.sigma_pow z)
  simp only [norm_mul, norm_pow] at this
  rw [hnorm, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 h0)) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow] at this
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination this

/-- **Estimate (4.26).** -/
theorem abs_log_norm_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 3 / 5) :
    |Real.log ‖1 - w‖| ≤ (1 + ‖w‖) * ‖w‖ := by
  have h1 : ‖-w‖ < 1 := by
    rw [norm_neg]
    linarith
  have h2 := Complex.norm_log_sub_logTaylor_le 2 h1
  have h3 : logTaylor (2 + 1) (-w) = -w - w ^ 2 / 2 := by
    simp [logTaylor, Finset.sum_range_succ]
    ring
  rw [h3, norm_neg, ← sub_eq_add_neg] at h2
  have h4 : ‖-w - w ^ 2 / 2‖ ≤ ‖w‖ + ‖w‖ ^ 2 / 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_neg, norm_div, norm_pow, RCLike.norm_ofNat]
  have h5 := norm_le_norm_add_norm_sub' (log (1 - w)) (-w - w ^ 2 / 2)
  have h6 : ‖w‖ ^ (2 + 1) * (1 - ‖w‖)⁻¹ / ((2 : ℕ) + 1) ≤ ‖w‖ ^ 2 / 2 := by
    have h7 : 0 < 1 - ‖w‖ := by linarith
    rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) two_pos]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ‖w‖) (show 0 ≤ 3 - 5 * ‖w‖ by linarith)]
  rw [← log_re]
  refine (abs_re_le_norm _).trans ?_
  nlinarith

/-- **Lemma 3**, the estimate (4.21). -/
theorem IsParam.abs_log_norm_sigma_sub_le (h : IsParam q d α) {z : ℂ} (hz : ‖z‖ ^ q ≤ 3 / 5) :
    |Real.log ‖sigma (lattice d α) z‖ - Real.log ‖z‖| ≤
      latticeConst q (lattice d α) * (‖z‖ ^ q + ‖z‖ ^ (2 * q)) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hq := h.four_le
  have hl1 : ∀ l : ↥(lattice d α \ {0}), 1 ≤ ‖(l : ℂ)‖ := fun l ↦
    h.one_le.trans (h.le_norm l.property.1 l.property.2)
  have hA : 0 ≤ latticeConst q (lattice d α) :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  by_cases hmem : z ∈ lattice d α
  · have h0 : z = 0 := by
      by_contra h0
      have h1 := h.one_le.trans (h.le_norm hmem h0)
      have := one_le_pow₀ h1 (n := q)
      linarith
    rw [h0, (sigma_eq_zero_iff hd h.im_pos).2 zero_mem_lattice, sub_self, abs_zero]
    positivity
  have hs : Summable fun l : ↥(lattice d α \ {0}) ↦ 1 / ‖(l : ℂ)‖ ^ q := by
    refine ((summable_inv_norm_sub_pow hd h.im_pos 0 (s := q) (by omega)).comp_injective
      (Set.inclusion_injective (Set.sdiff_subset : lattice d α \ {0} ⊆ _))).congr fun l ↦ ?_
    simp
  have hbound : ∀ l : ↥(lattice d α \ {0}), ‖Real.log ‖1 - z ^ q / (l : ℂ) ^ q‖‖ ≤
      (‖z‖ ^ q + ‖z‖ ^ (2 * q)) * (1 / ‖(l : ℂ)‖ ^ q) := by
    intro l
    have h1 : 1 ≤ ‖(l : ℂ)‖ ^ q := one_le_pow₀ (hl1 l)
    have h2 : ‖z ^ q / (l : ℂ) ^ q‖ = ‖z‖ ^ q * (1 / ‖(l : ℂ)‖ ^ q) := by
      rw [norm_div, norm_pow, norm_pow, mul_one_div]
    have h3 : 1 / ‖(l : ℂ)‖ ^ q ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h1
    have h4 : 0 ≤ 1 / ‖(l : ℂ)‖ ^ q := by positivity
    have h5 : ‖z ^ q / (l : ℂ) ^ q‖ ≤ 3 / 5 := by
      rw [h2]
      exact (mul_le_of_le_one_right (by positivity) h3).trans hz
    refine (abs_log_norm_one_sub_le h5).trans ?_
    rw [h2, two_mul, pow_add]
    have h6 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h4 h3)
      (mul_nonneg (pow_nonneg (norm_nonneg z) q) (pow_nonneg (norm_nonneg z) q))
    nlinarith
  have := tsum_of_norm_bounded (hs.hasSum.mul_left (‖z‖ ^ q + ‖z‖ ^ (2 * q))) hbound
  rw [h.log_norm_sigma hmem, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity),
    latticeConst]
  rw [Real.norm_eq_abs] at this
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  ring

/-- The eight points of the square lattice nearest to the origin. -/
private theorem exists_square_nearest :
    ∃ t : Finset ↥(lattice ((1 : ℝ) : ℂ) I \ {0}),
      (∀ W : ℂ, ∑ l ∈ t, Real.log ‖1 - W / (l : ℂ) ^ 4‖ =
        4 * (Real.log ‖1 - W‖ + Real.log ‖1 + W / 4‖)) ∧
      (∑ l ∈ t, 1 / ‖(l : ℂ)‖ ^ 4 = 5) ∧ ∀ l ∉ t, 16 ≤ ‖(l : ℂ)‖ ^ 4 := by
  set e : ℤ × ℤ → ℂ := fun p ↦ p.1 + p.2 * I with he
  have heinj : Function.Injective e := by
    intro a b hab
    have h1 := congrArg Complex.re hab
    have h2 := congrArg Complex.im hab
    simp only [he, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add, Int.cast_inj] at h1 h2
    exact Prod.ext h1 h2
  set E1 : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)} with hE1
  set E2 : Finset (ℤ × ℤ) := {(1, 1), (-1, 1), (1, -1), (-1, -1)} with hE2
  have hdisj : Disjoint E1 E2 := by decide
  set s : Finset ℂ := (E1.disjUnion E2 hdisj).map ⟨e, heinj⟩ with hs
  have hsmem : ∀ x ∈ s, x ∈ squareLattice \ {0} := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx
    refine ⟨⟨p.1, p.2, by simp [he]⟩, fun h0 ↦ ?_⟩
    have : p = (0, 0) := heinj (h0.trans (by simp [he]))
    subst this
    rw [Finset.mem_disjUnion, hE1, hE2] at hp
    revert hp
    decide
  have h4 : ∀ p ∈ E1, e p ^ 4 = 1 := by
    have hI : I ^ 4 = 1 := I_pow_four
    intro p hp
    simp only [hE1, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [he, hI, Even.neg_pow (by decide : Even 4)]
  have h4' : ∀ p ∈ E2, e p ^ 4 = -4 := by
    intro p hp
    simp only [hE2, Finset.mem_insert, Finset.mem_singleton] at hp
    have h1 : (1 + I) ^ 4 = -4 := by
      linear_combination (I ^ 2 + 4 * I + 5) * I_sq
    have h2 : (1 - I) ^ 4 = -4 := by
      linear_combination (I ^ 2 - 4 * I + 5) * I_sq
    rcases hp with rfl | rfl | rfl | rfl
    · simpa [he] using h1
    · rw [show e (-1, 1) = -(1 - I) by simp [he]; ring, Even.neg_pow (by decide), h2]
    · rw [show e (1, -1) = 1 - I by simp [he]; ring, h2]
    · rw [show e (-1, -1) = -(1 + I) by simp [he]; ring, Even.neg_pow (by decide), h1]
  have hcast : lattice ((1 : ℝ) : ℂ) I \ {0} = squareLattice \ {0} := by
    rw [squareLattice, ofReal_one]
  have hsum_s : ∀ g : ℂ → ℝ, ∑ x ∈ s, g x = ∑ p ∈ E1, g (e p) + ∑ p ∈ E2, g (e p) := by
    intro g
    rw [hs, Finset.sum_map, Finset.sum_disjUnion]
    rfl
  have hcard1 : E1.card = 4 := by rw [hE1]; decide
  have hcard2 : E2.card = 4 := by rw [hE2]; decide
  classical
  set t : Finset ↥(lattice ((1 : ℝ) : ℂ) I \ {0}) :=
    s.subtype (· ∈ lattice ((1 : ℝ) : ℂ) I \ {0}) with ht
  have htsum : ∀ g : ℂ → ℝ, ∑ l ∈ t, g l = ∑ x ∈ s, g x := fun g ↦
    Finset.sum_subtype_of_mem g fun x hx ↦ by
      rw [hcast]
      exact hsmem x hx
  refine ⟨t, fun W ↦ ?_, ?_, ?_⟩
  · have e1 : ∀ p ∈ E1, Real.log ‖1 - W / e p ^ 4‖ = Real.log ‖1 - W‖ := fun p hp ↦ by
      rw [h4 p hp, div_one]
    have e2 : ∀ p ∈ E2, Real.log ‖1 - W / e p ^ 4‖ = Real.log ‖1 + W / 4‖ := fun p hp ↦ by
      rw [h4' p hp, div_neg, sub_neg_eq_add]
    rw [htsum fun x ↦ Real.log ‖1 - W / x ^ 4‖, hsum_s fun x ↦ Real.log ‖1 - W / x ^ 4‖,
      Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
      hcard1, hcard2, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_add]
  · have e1 : ∀ p ∈ E1, 1 / ‖e p‖ ^ 4 = 1 := fun p hp ↦ by
      rw [← norm_pow, h4 p hp, norm_one, div_one]
    have e2 : ∀ p ∈ E2, 1 / ‖e p‖ ^ 4 = 1 / 4 := fun p hp ↦ by
      rw [← norm_pow, h4' p hp, norm_neg, RCLike.norm_ofNat]
    rw [htsum fun x ↦ 1 / ‖x‖ ^ 4, hsum_s fun x ↦ 1 / ‖x‖ ^ 4, Finset.sum_congr rfl e1,
      Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const, hcard1, hcard2]
    norm_num
  · intro l hl
    obtain ⟨m, n, hmn⟩ := l.property.1
    have hl' : (l : ℂ) = e (m, n) := by simp [he, hmn]
    have h2 : ‖(l : ℂ)‖ ^ 2 = ((m ^ 2 + n ^ 2 : ℤ) : ℝ) := by
      rw [Complex.sq_norm, hl', normSq_apply]
      simp [he]
      ring
    have : 4 ≤ m ^ 2 + n ^ 2 := by
      by_contra hc
      have hm1 : -1 ≤ m := by nlinarith
      have hm2 : m ≤ 1 := by nlinarith
      have hn1 : -1 ≤ n := by nlinarith
      have hn2 : n ≤ 1 := by nlinarith
      have h0 : (m, n) ≠ (0, 0) := fun h0 ↦ l.property.2 <| by
        rw [Set.mem_singleton_iff, hl', h0]
        simp [he]
      refine hl (by
        rw [ht, Finset.mem_subtype, hs, hl']
        refine Finset.mem_map_of_mem ⟨e, heinj⟩ ?_
        rw [Finset.mem_disjUnion, hE1, hE2]
        revert h0
        interval_cases m <;> interval_cases n <;> decide)
    have h5 : (4 : ℝ) ≤ ‖(l : ℂ)‖ ^ 2 := by
      rw [h2]
      exact_mod_cast this
    nlinarith

/-- The estimate (4.26) for the factors of the eight points of the square lattice. -/
private theorem abs_log_norm_square_pair_le {W : ℂ} {y : ℝ} (hW : ‖W‖ ≤ 1 / 16)
    (hy : y = 3 / 4 * ‖W‖ + 1 / 4 * ‖W‖ ^ 2) :
    |Real.log ‖1 - W‖ + Real.log ‖1 + W / 4‖| ≤ y * (1 + y) := by
  have hne : ∀ v : ℂ, ‖v‖ < 1 → ‖1 - v‖ ≠ 0 := fun v hv h0 ↦ by
    rw [norm_eq_zero, sub_eq_zero] at h0
    rw [← h0, norm_one] at hv
    exact lt_irrefl _ hv
  have h1 : ‖1 - W‖ ≠ 0 := hne W (by linarith)
  have h2 : ‖1 + W / 4‖ ≠ 0 := by
    have := hne (-(W / 4)) (by rw [norm_neg, norm_div, RCLike.norm_ofNat]; linarith)
    rwa [sub_neg_eq_add] at this
  set v : ℂ := 3 / 4 * W + W ^ 2 / 4 with hv
  have h3 : ‖v‖ ≤ y := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_div, norm_div, norm_pow W 2, RCLike.norm_ofNat,
      RCLike.norm_ofNat, hy]
    ring
  have h5 : y ≤ 3 / 5 := by
    rw [hy]
    nlinarith [norm_nonneg W]
  rw [← Real.log_mul h1 h2, ← norm_mul,
    show (1 - W) * (1 + W / 4) = 1 - v by rw [hv]; ring]
  refine (abs_log_norm_one_sub_le (h3.trans h5)).trans ?_
  rw [mul_comm y]
  exact mul_le_mul (by linarith) h3 (norm_nonneg _) (by linarith [norm_nonneg v])

/-- A sharper form of Lemma 3 for the square lattice: the four points of the lattice with modulus
`1` and the four points with modulus `√2`, which have fourth powers `1` and `-4`, are considered
together. -/
theorem abs_log_norm_sigma_square_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |Real.log ‖sigma squareLattice z‖ - Real.log ‖z‖| ≤
      (3 / 4 * ‖z‖ ^ 4 + 1 / 4 * ‖z‖ ^ 8) * (1 + (3 / 4 * ‖z‖ ^ 4 + 1 / 4 * ‖z‖ ^ 8)) +
        (latticeConst 4 squareLattice - 5 / 4) * (‖z‖ ^ 4 * (1 + ‖z‖ ^ 4 / 16)) := by
  have h : IsParam 4 1 I := .square
  have hΛ : squareLattice = lattice ((1 : ℝ) : ℂ) I := by rw [squareLattice, ofReal_one]
  have hz4 : ‖z‖ ^ 4 ≤ 1 / 16 :=
    (pow_le_pow_left₀ (norm_nonneg z) hz 4).trans_eq (by norm_num)
  have hz8 : ‖z‖ ^ 8 = (‖z‖ ^ 4) ^ 2 := by ring
  have hd : ((1 : ℝ) : ℂ) ≠ 0 := by simp
  have hA : latticeConst 4 squareLattice =
      1 / 4 * ∑' l : ↥(lattice ((1 : ℝ) : ℂ) I \ {0}), 1 / ‖(l : ℂ)‖ ^ 4 := by
    rw [hΛ, latticeConst, Nat.cast_ofNat]
  have hsum : Summable fun l : ↥(lattice ((1 : ℝ) : ℂ) I \ {0}) ↦ 1 / ‖(l : ℂ)‖ ^ 4 := by
    refine ((summable_inv_norm_sub_pow hd h.im_pos 0 (s := 4) (by norm_num)).comp_injective
      (Set.inclusion_injective (Set.sdiff_subset : lattice _ I \ {0} ⊆ _))).congr fun l ↦ ?_
    simp
  obtain ⟨t, htlog, htinv, hfar⟩ := exists_square_nearest
  by_cases hmem : z ∈ lattice ((1 : ℝ) : ℂ) I
  · have h0 : z = 0 := by
      by_contra h0
      have := h.le_norm hmem h0
      linarith
    have h5 : 0 ≤ latticeConst 4 squareLattice - 5 / 4 := by
      have := hsum.sum_le_tsum t fun _ _ ↦ by positivity
      rw [htinv] at this
      rw [hA]
      linarith
    rw [h0, hΛ, (sigma_eq_zero_iff hd h.im_pos).2 zero_mem_lattice, norm_zero, sub_self,
      abs_zero, ← hΛ]
    positivity
  set g : ↥(lattice ((1 : ℝ) : ℂ) I \ {0}) → ℝ :=
    fun l ↦ Real.log ‖1 - z ^ 4 / (l : ℂ) ^ 4‖ with hg
  set W : ℂ := z ^ 4 with hW
  have hWn : ‖W‖ = ‖z‖ ^ 4 := by rw [hW, norm_pow]
  have hbound : ∀ l : ↥((↑t : Set ↥(lattice ((1 : ℝ) : ℂ) I \ {0}))ᶜ),
      ‖g l‖ ≤ (1 + ‖z‖ ^ 4 / 16) * ‖z‖ ^ 4 * (1 / ‖(l.val.val : ℂ)‖ ^ 4) := by
    rintro ⟨l, hl⟩
    have h16 := hfar l (by simpa using hl)
    have h1 : ‖W / (l : ℂ) ^ 4‖ = ‖z‖ ^ 4 * (1 / ‖(l : ℂ)‖ ^ 4) := by
      rw [norm_div, hWn, norm_pow, mul_one_div]
    have h2 : 1 / ‖(l : ℂ)‖ ^ 4 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h16
    have : 0 ≤ 1 / ‖(l : ℂ)‖ ^ 4 := by positivity
    have h5 : ‖W / (l : ℂ) ^ 4‖ ≤ ‖z‖ ^ 4 / 16 := by
      rw [h1, div_eq_mul_one_div (‖z‖ ^ 4)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    refine (abs_log_norm_one_sub_le (h5.trans (by linarith))).trans ?_
    refine (mul_le_mul_of_nonneg_right (by linarith : _ ≤ 1 + ‖z‖ ^ 4 / 16)
      (norm_nonneg _)).trans_eq ?_
    rw [h1, mul_assoc]
  have hgs : Summable g := by
    have h1 : Summable fun l : ↥(lattice ((1 : ℝ) : ℂ) I \ {0}) ↦ ‖-(W / (l : ℂ) ^ 4)‖ := by
      refine (hsum.mul_left (‖z‖ ^ 4)).congr fun l ↦ ?_
      rw [norm_neg, norm_div, hWn, norm_pow, mul_one_div]
    refine h1.summable_log_norm_one_add.congr fun l ↦ ?_
    rw [← sub_eq_add_neg]
  have hsplit := hgs.sum_add_tsum_compl (s := t)
  have htg : ∑ l ∈ t, g l = 4 * (Real.log ‖1 - W‖ + Real.log ‖1 + W / 4‖) := htlog W
  have hrest := tsum_of_norm_bounded
    (((hsum.subtype (· ∈ (↑t : Set _)ᶜ)).hasSum).mul_left ((1 + ‖z‖ ^ 4 / 16) * ‖z‖ ^ 4)) hbound
  have hcompl := hsum.sum_add_tsum_compl (s := t)
  rw [htinv] at hcompl
  set y : ℝ := 3 / 4 * ‖z‖ ^ 4 + 1 / 4 * ‖z‖ ^ 8 with hy
  have hfirst : |Real.log ‖1 - W‖ + Real.log ‖1 + W / 4‖| ≤ y * (1 + y) :=
    abs_log_norm_square_pair_le (hWn.trans_le hz4) (by rw [hWn, hy, hz8])
  have hlog : Real.log ‖sigma squareLattice z‖ - Real.log ‖z‖ = 1 / 4 * ∑' l, g l := by
    rw [hΛ, h.log_norm_sigma hmem, add_sub_cancel_left, Nat.cast_ofNat]
  rw [hlog, ← hsplit, htg, mul_add, ← mul_assoc,
    show (1 : ℝ) / 4 * 4 = 1 by norm_num, one_mul, hA]
  refine (abs_add_le _ _).trans (add_le_add hfirst ?_)
  rw [Real.norm_eq_abs] at hrest
  simp only [Function.comp_def] at hrest
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  refine (mul_le_mul_of_nonneg_left hrest (by norm_num)).trans_eq ?_
  rw [← hcompl]
  ring

/-- `e^{πi/3}` is a root of `x³ = -1`. -/
private theorem exp_pi_div_three_pow_three : exp (π / 3 * I) ^ 3 = -1 := by
  rw [← exp_natCast_mul, ← exp_pi_mul_I]
  push_cast
  ring_nf

/-- `e^{πi/3}` is a root of `x² = x - 1`. -/
private theorem exp_pi_div_three_sq : exp (π / 3 * I) ^ 2 = exp (π / 3 * I) - 1 := by
  have h : exp (π / 3 * I) + 1 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have h1 := IsParam.triangular.im_pos
    rw [add_im, one_im, add_zero, zero_im] at him
    exact h1.ne' him
  refine mul_left_cancel₀ h ?_
  linear_combination exp_pi_div_three_pow_three

/-- `3 b = d + α d` for the centre of a triangle. -/
private theorem three_mul_center :
    3 * center 6 triSide = triSide + exp (π / 3 * I) * triSide := by
  have h3 : (√3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 : (√3 : ℂ) ≠ 0 := by
    exact_mod_cast (show √3 ≠ 0 by positivity)
  have he : exp (π / 3 * I) = 1 / 2 + √3 / 2 * I := by
    rw [show (π : ℂ) / 3 = ((π / 3 : ℝ) : ℂ) by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  rw [center, Nat.cast_ofNat, Real.tan_pi_div_six, he]
  push_cast
  field_simp
  linear_combination (-(I * triSide)) * h3

/-- Rotation about the centre of a triangle preserves `h`. -/
private theorem potential_center_rot {x : ℂ} (hx : center 6 triSide + x ∉ triangularLattice) :
    center 6 triSide + exp (π / 3 * I) ^ 2 * x ∉ triangularLattice ∧
      potential triangularLattice (center 6 triSide + exp (π / 3 * I) ^ 2 * x) =
        potential triangularLattice (center 6 triSide + x) := by
  have h : IsParam 6 triSide (exp (π / 3 * I)) := .triangular
  have h3b : 3 * center 6 triSide = triSide + exp (π / 3 * I) * triSide := three_mul_center
  have hα3 : exp (π / 3 * I) ^ 3 = -1 := exp_pi_div_three_pow_three
  have hα2 : exp (π / 3 * I) ^ 2 = exp (π / 3 * I) - 1 := exp_pi_div_three_sq
  change center 6 triSide + x ∉ lattice (triSide : ℂ) (exp (π / 3 * I)) at hx
  change _ ∉ lattice (triSide : ℂ) (exp (π / 3 * I)) ∧
    potential (lattice (triSide : ℂ) (exp (π / 3 * I))) _ =
      potential (lattice (triSide : ℂ) (exp (π / 3 * I))) _
  generalize center 6 triSide = b at hx h3b ⊢
  generalize exp (π / 3 * I) = α at h hx h3b hα3 hα2 ⊢
  have e : b + α ^ 2 * x = α * (α * (b + x)) + triSide := by
    refine mul_left_cancel₀ (three_ne_zero (α := ℂ)) ?_
    linear_combination (1 - α ^ 2) * h3b - (triSide : ℂ) * hα3 - (triSide : ℂ) * hα2
  have hrot : α * (α * (b + x)) ∉ lattice (triSide : ℂ) α := by
    rw [h.mul_mem_iff, h.mul_mem_iff]
    exact hx
  have hdmem : (triSide : ℂ) ∈ lattice (triSide : ℂ) α := ⟨1, 0, by simp⟩
  refine ⟨fun hc ↦ hrot ?_, ?_⟩
  · rw [e] at hc
    exact (add_mem_lattice_iff hdmem).1 hc
  · rw [e, h.potential_add hrot hdmem, h.potential_mul, h.potential_mul]

/-- The factorisation of `σ(b + w) / σ(b)` at the centre `b` of a triangle. -/
private theorem hasProd_sigma_center_div (w : ℂ) :
    HasProd (fun l : lattice (triSide : ℂ) (exp (π / 3 * I)) ↦
      (1 - w / ((l : ℂ) - center 6 triSide)) *
        exp (w / l + (2 * center 6 triSide * w + w ^ 2) / (2 * (l : ℂ) ^ 2)))
      (sigma (lattice triSide (exp (π / 3 * I))) (center 6 triSide + w) /
        sigma (lattice triSide (exp (π / 3 * I))) (center 6 triSide)) := by
  classical
  have h : IsParam 6 triSide (exp (π / 3 * I)) := .triangular
  have hd : (triSide : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hbmem := h.center_notMem
  generalize center 6 triSide = b at hbmem ⊢
  generalize exp (π / 3 * I) = α at h hbmem ⊢
  have hb0 : b ≠ 0 := fun h0 ↦ hbmem (h0 ▸ zero_mem_lattice)
  obtain ⟨P, hP, hσ⟩ := hasProd_sigma hd h.im_pos (b + w)
  obtain ⟨R, hR, hσb⟩ := hasProd_sigma hd h.im_pos b
  have hR0 : R ≠ 0 := fun h0 ↦ hbmem <| (sigma_eq_zero_iff hd h.im_pos).1 <| by
    rw [hσb, h0, mul_zero]
  have hprod := (hP.mul (hR.inv₀ hR0)).mul
    (hasProd_ite_eq (⟨0, zero_mem_lattice⟩ : lattice (triSide : ℂ) α) (1 + w / b))
  have hval : sigma (lattice triSide α) (b + w) / sigma (lattice triSide α) b =
      P * R⁻¹ * (1 + w / b) := by
    rw [hσ, hσb]
    field_simp
  rw [hval]
  refine hprod.congr_fun fun l ↦ ?_
  by_cases hl : l = ⟨0, zero_mem_lattice⟩
  · subst hl
    simp [div_neg, sub_neg_eq_add]
  have hl0 : (l : ℂ) ≠ 0 := fun h0 ↦ hl (Subtype.ext h0)
  have hlb : (l : ℂ) - b ≠ 0 := fun h0 ↦ hbmem (sub_eq_zero.1 h0 ▸ l.property)
  have hbl : 1 - b / (l : ℂ) ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hl0] at h0
    exact hlb (by rw [h0, sub_self])
  rw [ite_eq_right hl, mul_one]
  have e1 : 1 - (b + w) / (l : ℂ) = (1 - w / ((l : ℂ) - b)) * (1 - b / l) := by
    field_simp
    ring
  have e2 : (b + w) / (l : ℂ) + (b + w) ^ 2 / (2 * (l : ℂ) ^ 2) =
      (w / l + (2 * b * w + w ^ 2) / (2 * (l : ℂ) ^ 2)) +
        (b / l + b ^ 2 / (2 * (l : ℂ) ^ 2)) := by ring
  rw [e1, e2, exp_add (w / (l : ℂ) + (2 * b * w + w ^ 2) / (2 * (l : ℂ) ^ 2)), mul_mul_mul_comm,
    mul_inv_cancel_right₀ (mul_ne_zero hbl (exp_ne_zero _))]

/-- The analogue of (4.25) at the centre `b` of a triangle: the function `h` near `b`. -/
theorem potential_center_add {ζ : ℂ}
    (hζ : center 6 triSide + ζ ∉ triangularLattice) :
    potential triangularLattice (center 6 triSide + ζ) =
      potential triangularLattice (center 6 triSide) + ‖ζ‖ ^ 2 / 4 -
        1 / (6 * π) * ∑' l : triangularLattice,
          Real.log ‖1 - ζ ^ 3 / ((l : ℂ) - center 6 triSide) ^ 3‖ := by
  have h : IsParam 6 triSide (exp (π / 3 * I)) := .triangular
  have hd : (triSide : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hω3 : IsPrimitiveRoot (exp (π / 3 * I) ^ 2) 3 :=
    h.isPrimitiveRoot.pow (by norm_num) (by norm_num)
  have hωn : ‖exp (π / 3 * I) ^ 2‖ = 1 := by rw [norm_pow, h.norm_eq_one, one_pow]
  have hrot : ∀ x : ℂ, center 6 triSide + x ∉ triangularLattice →
      center 6 triSide + exp (π / 3 * I) ^ 2 * x ∉ triangularLattice ∧
      potential triangularLattice (center 6 triSide + exp (π / 3 * I) ^ 2 * x) =
        potential triangularLattice (center 6 triSide + x) :=
    fun x hx ↦ potential_center_rot hx
  have hdiv := hasProd_sigma_center_div
  have hbmem : center 6 triSide ∉ lattice (triSide : ℂ) (exp (π / 3 * I)) := h.center_notMem
  have hpot : ∀ z, potential triangularLattice z =
      -(1 / (2 * π)) * Real.log ‖sigma (lattice triSide (exp (π / 3 * I))) z‖ + ‖z‖ ^ 2 / 4 :=
    fun z ↦ rfl
  change potential triangularLattice (center 6 triSide + ζ) =
    potential triangularLattice (center 6 triSide) + ‖ζ‖ ^ 2 / 4 - 1 / (6 * π) *
      ∑' l : lattice (triSide : ℂ) (exp (π / 3 * I)),
        Real.log ‖1 - ζ ^ 3 / ((l : ℂ) - center 6 triSide) ^ 3‖
  generalize center 6 triSide = b at hζ hrot hdiv hbmem ⊢
  generalize exp (π / 3 * I) ^ 2 = ω at hω3 hωn hrot
  have hω1 : 1 + ω + ω ^ 2 = 0 := by
    have := hω3.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ] using this
  have hω2 : 1 + ω ^ 2 + ω ^ 4 = 0 := by
    linear_combination hω1 + ω * hω3.pow_eq_one
  have h1 := hrot ζ hζ
  have h2 := hrot (ω * ζ) h1.1
  have hmem : ∀ k ∈ Finset.range 3, b + ω ^ k * ζ ∉ triangularLattice ∧
      potential triangularLattice (b + ω ^ k * ζ) = potential triangularLattice (b + ζ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    interval_cases k
    · rw [pow_zero, one_mul]
      exact ⟨hζ, rfl⟩
    · rw [pow_one]
      exact h1
    · rw [pow_two, mul_assoc]
      exact ⟨h2.1, h2.2.trans h1.2⟩
  have hne : ∀ z ∉ lattice (triSide : ℂ) (exp (π / 3 * I)),
      sigma (lattice triSide (exp (π / 3 * I))) z ≠ 0 := fun z hz h0 ↦
    hz ((sigma_eq_zero_iff hd h.im_pos).1 h0)
  have hQ0 : ∏ k ∈ Finset.range 3, sigma (lattice triSide (exp (π / 3 * I))) (b + ω ^ k * ζ) /
      sigma (lattice triSide (exp (π / 3 * I))) b ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k hk ↦ div_ne_zero (hne _ (hmem k hk).1) (hne _ hbmem)
  have hv : HasProd (fun l : lattice (triSide : ℂ) (exp (π / 3 * I)) ↦
      1 - ζ ^ 3 / ((l : ℂ) - b) ^ 3)
      (∏ k ∈ Finset.range 3, sigma (lattice triSide (exp (π / 3 * I))) (b + ω ^ k * ζ) /
        sigma (lattice triSide (exp (π / 3 * I))) b) := by
    refine (hasProd_prod fun k _ ↦ hdiv (ω ^ k * ζ)).congr_fun fun l ↦ ?_
    rw [Finset.prod_mul_distrib, ← exp_sum]
    have e1 : ∑ k ∈ Finset.range 3, (ω ^ k * ζ / (l : ℂ) +
        (2 * b * (ω ^ k * ζ) + (ω ^ k * ζ) ^ 2) / (2 * (l : ℂ) ^ 2)) = 0 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      linear_combination (ζ / (l : ℂ) + b * ζ / (l : ℂ) ^ 2) * hω1
        + ζ ^ 2 / (2 * (l : ℂ) ^ 2) * hω2
    rw [e1, exp_zero, mul_one, ← div_pow, ← prod_one_sub_pow_mul hω3 (by norm_num)]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_div_assoc]
  have hS := log_norm_of_hasProd_one_sub
    (u := fun l : lattice (triSide : ℂ) (exp (π / 3 * I)) ↦ ζ ^ 3 / ((l : ℂ) - b) ^ 3)
    (by
      refine ((summable_inv_norm_sub_pow hd h.im_pos b (s := 3) (by norm_num)).mul_left
        (‖ζ‖ ^ 3)).congr fun l ↦ ?_
      rw [norm_div, norm_pow, norm_pow, mul_one_div]) hv hQ0
  rw [norm_prod, Real.log_prod fun k hk ↦
    norm_ne_zero_iff.2 (div_ne_zero (hne _ (hmem k hk).1) (hne _ hbmem))] at hS
  rw [Finset.sum_congr rfl fun k hk ↦ show Real.log ‖sigma (lattice triSide (exp (π / 3 * I)))
      (b + ω ^ k * ζ) / sigma (lattice triSide (exp (π / 3 * I))) b‖ =
      Real.log ‖sigma (lattice triSide (exp (π / 3 * I))) (b + ω ^ k * ζ)‖ -
        Real.log ‖sigma (lattice triSide (exp (π / 3 * I))) b‖ by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.2 (hne _ (hmem k hk).1))
      (norm_ne_zero_iff.2 (hne _ hbmem))]] at hS
  have hsq : ∑ k ∈ Finset.range 3, ‖b + ω ^ k * ζ‖ ^ 2 = 3 * ‖b‖ ^ 2 + 3 * ‖ζ‖ ^ 2 := by
    have e1 : ∀ k, ‖b + ω ^ k * ζ‖ ^ 2 =
        ‖b‖ ^ 2 + ‖ζ‖ ^ 2 + 2 * (b * conj (ω ^ k * ζ)).re := fun k ↦ by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, normSq_add, map_mul normSq, map_pow,
        normSq_eq_norm_sq ω, hωn, one_pow, one_pow, one_mul]
    have e2 : ∑ k ∈ Finset.range 3, (b * conj (ω ^ k * ζ)).re = 0 := by
      rw [← re_sum, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul,
        hω3.geom_sum_eq_zero (by norm_num), zero_mul, map_zero, mul_zero, zero_re]
    simp_rw [e1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, e2, Finset.sum_const, Finset.card_range]
    ring
  have hsum : ∑ k ∈ Finset.range 3, potential triangularLattice (b + ω ^ k * ζ) =
      3 * potential triangularLattice (b + ζ) := by
    rw [Finset.sum_congr rfl fun k hk ↦ (hmem k hk).2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_ofNat]
  rw [hS]
  simp_rw [hpot] at hsum ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hsq] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (-1 / 3 : ℝ) * hsum

/-- The centre of a triangle has distance `|b|` to the nearest points of the lattice. -/
private theorem norm_center_le_norm_sub {l : ℂ}
    (hl : l ∈ lattice (triSide : ℂ) (exp (π / 3 * I))) :
    ‖center 6 triSide‖ ≤ ‖l - center 6 triSide‖ := by
  obtain ⟨m, n, rfl⟩ := hl
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  have hint : m + n ≤ m ^ 2 + m * n + n ^ 2 := by
    have h1 : ∀ k : ℤ, 0 ≤ k * (k - 1) := fun k ↦ by
      rcases le_or_gt k 0 with hk | hk
      · exact mul_nonneg_of_nonpos_of_nonpos hk (by omega)
      · exact mul_nonneg hk.le (by omega)
    nlinarith [h1 m, h1 n, h1 (m + n)]
  have hreal : (m : ℝ) + n ≤ (m : ℝ) ^ 2 + m * n + (n : ℝ) ^ 2 := by exact_mod_cast hint
  have he : exp (π / 3 * I) = 1 / 2 + √3 / 2 * I := by
    rw [show (π : ℂ) / 3 = ((π / 3 : ℝ) : ℂ) by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have hb : center 6 triSide =
      ((triSide / 2 : ℝ) : ℂ) + ((triSide / 2 * (√3)⁻¹ : ℝ) : ℂ) * I := by
    rw [center, Nat.cast_ofNat, Real.tan_pi_div_six]
    push_cast
    ring
  have hlc : (m : ℂ) * triSide + n * (exp (π / 3 * I) * triSide) =
      (((m + n / 2) * triSide : ℝ) : ℂ) + ((n * (√3 / 2) * triSide : ℝ) : ℂ) * I := by
    rw [he]
    push_cast
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hsub : ∀ x y u v : ℝ, (x : ℂ) + y * I - (u + v * I) =
      ((x - u : ℝ) : ℂ) + ((y - v : ℝ) : ℂ) * I := by
    intros
    push_cast
    ring
  rw [Complex.sq_norm, Complex.sq_norm, hb, hlc, hsub, normSq_add_mul_I, normSq_add_mul_I]
  have key : ((m + n / 2) * triSide - triSide / 2) ^ 2 +
      (n * (√3 / 2) * triSide - triSide / 2 * (√3)⁻¹) ^ 2 =
      (triSide / 2) ^ 2 + (triSide / 2 * (√3)⁻¹) ^ 2 +
        triSide ^ 2 * ((m : ℝ) ^ 2 + m * n + (n : ℝ) ^ 2 - (m + n)) := by
    field_simp
    linear_combination (triSide ^ 2 * (n : ℝ) ^ 2 * √3 ^ 2) * h3
  rw [key]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by linarith))

/-- The expansion of `h` at the centre of a triangle, with the estimate of its terms. -/
private theorem potential_center_add_sub {ζ : ℂ} (hζ : ‖ζ‖ ≤ ‖center 6 triSide‖ / 2) :
    center 6 triSide + ζ ∉ triangularLattice ∧
    potential triangularLattice (center 6 triSide + ζ) -
        potential triangularLattice (center 6 triSide) - ‖ζ‖ ^ 2 / 4 =
      -(1 / (6 * π) * ∑' l : triangularLattice,
        Real.log ‖1 - ζ ^ 3 / ((l : ℂ) - center 6 triSide) ^ 3‖) ∧
    ∀ l : triangularLattice, ‖Real.log ‖1 - ζ ^ 3 / ((l : ℂ) - center 6 triSide) ^ 3‖‖ ≤
      9 / 8 * ‖ζ‖ ^ 3 * (1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) := by
  have h : IsParam 6 triSide (exp (π / 3 * I)) := .triangular
  have hb0 : 0 < ‖center 6 triSide‖ :=
    norm_pos_iff.2 fun h0 ↦ h.center_notMem (h0 ▸ zero_mem_lattice)
  have hmem : center 6 triSide + ζ ∉ triangularLattice := fun hc ↦ by
    have := norm_center_le_norm_sub hc
    rw [add_sub_cancel_left] at this
    linarith
  refine ⟨hmem, by rw [potential_center_add hmem]; ring, fun l ↦ ?_⟩
  have h1 := norm_center_le_norm_sub l.property
  have h2 : 0 < ‖(l : ℂ) - center 6 triSide‖ := hb0.trans_le h1
  have h3 : ‖ζ ^ 3 / ((l : ℂ) - center 6 triSide) ^ 3‖ =
      ‖ζ‖ ^ 3 * (1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) := by
    rw [norm_div, norm_pow, norm_pow, mul_one_div]
  have h4 : ‖ζ ^ 3 / ((l : ℂ) - center 6 triSide) ^ 3‖ ≤ 1 / 8 := by
    rw [h3, mul_one_div, div_le_iff₀ (pow_pos h2 3)]
    have h5 : ‖ζ‖ ≤ ‖(l : ℂ) - center 6 triSide‖ / 2 := by linarith
    exact (pow_le_pow_left₀ (norm_nonneg ζ) h5 3).trans_eq (by ring)
  refine (abs_log_norm_one_sub_le (h4.trans (by norm_num))).trans ?_
  refine (mul_le_mul_of_nonneg_right (by linarith : _ ≤ (9 / 8 : ℝ)) (norm_nonneg _)).trans_eq ?_
  rw [h3, mul_assoc]

/-- The estimate (4.26) for the product of the two factors of the nearest points. -/
private theorem abs_log_norm_pair_le {W : ℂ} {y : ℝ} (hW : ‖W‖ ≤ 1 / 8)
    (hy : y = 7 / 8 * ‖W‖ + 1 / 8 * ‖W‖ ^ 2) :
    |Real.log ‖1 - W‖ + Real.log ‖1 + W / 8‖| ≤ y * (1 + y) := by
  have hne : ∀ v : ℂ, ‖v‖ < 1 → ‖1 - v‖ ≠ 0 := fun v hv h0 ↦ by
    rw [norm_eq_zero, sub_eq_zero] at h0
    rw [← h0, norm_one] at hv
    exact lt_irrefl _ hv
  have h1 : ‖1 - W‖ ≠ 0 := hne W (by linarith)
  have h2 : ‖1 + W / 8‖ ≠ 0 := by
    have := hne (-(W / 8)) (by rw [norm_neg, norm_div, RCLike.norm_ofNat]; linarith)
    rwa [sub_neg_eq_add] at this
  set v : ℂ := 7 / 8 * W + W ^ 2 / 8 with hv
  have h3 : ‖v‖ ≤ y := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_div, norm_div, norm_pow W 2, RCLike.norm_ofNat, RCLike.norm_ofNat,
      hy]
    ring
  have h5 : y ≤ 3 / 5 := by
    rw [hy]
    nlinarith [norm_nonneg W]
  rw [← Real.log_mul h1 h2, ← norm_mul,
    show (1 - W) * (1 + W / 8) = 1 - v by rw [hv]; ring]
  refine (abs_log_norm_one_sub_le (h3.trans h5)).trans ?_
  rw [mul_comm y]
  exact mul_le_mul (by linarith) h3 (norm_nonneg _) (by linarith [norm_nonneg v])

/-- The analogue of Lemma 3 at the centre `b` of a triangle. -/
theorem abs_potential_center_add_sub_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ ‖center 6 triSide‖ / 2) :
    |potential triangularLattice (center 6 triSide + ζ) -
        potential triangularLattice (center 6 triSide) - ‖ζ‖ ^ 2 / 4| ≤
      1 / (2 * π) * (9 / 8 * ‖ζ‖ ^ 3 *
        (1 / 3 * ∑' l : triangularLattice, 1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3)) := by
  obtain ⟨-, hdiff, hbound⟩ := potential_center_add_sub hζ
  have hd : (triSide : ℂ) ≠ 0 := by exact_mod_cast IsParam.triangular.pos.ne'
  have hsum : Summable fun l : triangularLattice ↦ 1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3 :=
    summable_inv_norm_sub_pow hd IsParam.triangular.im_pos _ (by norm_num)
  have := tsum_of_norm_bounded (hsum.hasSum.mul_left (9 / 8 * ‖ζ‖ ^ 3)) hbound
  rw [Real.norm_eq_abs] at this
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  ring

/-- The differences `λ - b` for the three points `λ` of the triangular lattice nearest to the
centre `b` and the three points at distance `2 |b|`, through their cubes. -/
private theorem cube_sub_center {α b d : ℂ} (h3b : 3 * b = d + α * d) (hα3 : α ^ 3 = -1)
    (hα2 : α ^ 2 = α - 1) :
    ((0 - b) ^ 3 = -b ^ 3 ∧ (d - b) ^ 3 = -b ^ 3 ∧ (α * d - b) ^ 3 = -b ^ 3) ∧
      (d + α * d - b) ^ 3 = 8 * b ^ 3 ∧ (α * d - d - b) ^ 3 = 8 * b ^ 3 ∧
      (d - α * d - b) ^ 3 = 8 * b ^ 3 := by
  have h6 : (α ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show α ^ (2 * 3) = (α ^ 3) ^ 2 by rw [← pow_mul], hα3]
    ring
  have h12 : (α ^ 4) ^ 3 = 1 := by
    rw [← pow_mul, show α ^ (4 * 3) = (α ^ 3) ^ 4 by rw [← pow_mul], hα3]
    ring
  refine ⟨⟨by ring, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have : d - b = -(α ^ 2 * b) := by
      refine mul_left_cancel₀ (three_ne_zero (α := ℂ)) ?_
      linear_combination (α ^ 2 - 1) * h3b + d * hα3 + d * hα2
    rw [this, Odd.neg_pow (by decide), mul_pow, h6, one_mul]
  · have : α * d - b = -(α ^ 4 * b) := by
      refine mul_left_cancel₀ (three_ne_zero (α := ℂ)) ?_
      linear_combination (α ^ 4 - 1) * h3b + d * (α + α ^ 2) * hα3 - d * hα2
    rw [this, Odd.neg_pow (by decide), mul_pow, h12, one_mul]
  · rw [← h3b]
    ring
  · have : α * d - d - b = 2 * (α ^ 2 * b) := by
      refine mul_left_cancel₀ (three_ne_zero (α := ℂ)) ?_
      linear_combination (-2 * α ^ 2 - 1) * h3b - 2 * d * hα3 - 2 * d * hα2
    rw [this, mul_pow, mul_pow, h6]
    ring
  · have : d - α * d - b = 2 * (α ^ 4 * b) := by
      refine mul_left_cancel₀ (three_ne_zero (α := ℂ)) ?_
      linear_combination (-2 * α ^ 4 - 1) * h3b - 2 * d * (α + α ^ 2) * hα3 + 2 * d * hα2
    rw [this, mul_pow, mul_pow, h12]
    ring

/-- The three points of the triangular lattice nearest to the centre of a triangle and the three
points at distance `2 |b|`. -/
private theorem exists_triangle_nearest {α b : ℂ} (h : IsParam 6 triSide α)
    (h3b : 3 * b = triSide + α * triSide) (hα3 : α ^ 3 = -1) (hα2 : α ^ 2 = α - 1) :
    ∃ t : Finset (lattice (triSide : ℂ) α),
      (∀ ζ : ℂ, ∑ l ∈ t, Real.log ‖1 - ζ ^ 3 / ((l : ℂ) - b) ^ 3‖ =
        3 * (Real.log ‖1 - -(ζ ^ 3 / b ^ 3)‖ + Real.log ‖1 + -(ζ ^ 3 / b ^ 3) / 8‖)) ∧
      ∑ l ∈ t, 1 / ‖(l : ℂ) - b‖ ^ 3 = 27 / 8 / ‖b‖ ^ 3 := by
  have hd : (triSide : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  set e : ℤ × ℤ → ℂ := fun p ↦ p.1 * triSide + p.2 * (α * triSide) with he
  have heinj : Function.Injective e := by
    intro x y hxy
    have h1 : ((x.1 - y.1 : ℤ) : ℂ) + ((x.2 - y.2 : ℤ) : ℂ) * α = 0 := by
      refine mul_right_cancel₀ hd ?_
      simp only [he] at hxy
      push_cast
      linear_combination hxy
    have h2 := congrArg Complex.im h1
    rw [add_im, intCast_im, zero_add, mul_im, intCast_re, intCast_im, zero_mul, add_zero,
      zero_im] at h2
    have h3 : x.2 - y.2 = 0 := by exact_mod_cast (mul_eq_zero.1 h2).resolve_right h.im_pos.ne'
    rw [h3, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h1
    exact Prod.ext (by omega) (by omega)
  set E1 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)} with hE1
  set E2 : Finset (ℤ × ℤ) := {(1, 1), (-1, 1), (1, -1)} with hE2
  have hdisj : Disjoint E1 E2 := by decide
  set s : Finset ℂ := (E1.disjUnion E2 hdisj).map ⟨e, heinj⟩ with hs
  have hsmem : ∀ x ∈ s, x ∈ lattice (triSide : ℂ) α := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨p.1, p.2, rfl⟩
  classical
  set t : Finset (lattice (triSide : ℂ) α) := s.subtype (· ∈ lattice (triSide : ℂ) α) with ht
  have htsum : ∀ g : ℂ → ℝ, ∑ l ∈ t, g l = ∑ p ∈ E1, g (e p) + ∑ p ∈ E2, g (e p) := fun g ↦ by
    rw [ht, Finset.sum_subtype_of_mem g hsmem, hs, Finset.sum_map, Finset.sum_disjUnion]
    rfl
  have hcard1 : E1.card = 3 := by
    rw [hE1]
    decide
  have hcard2 : E2.card = 3 := by
    rw [hE2]
    decide
  obtain ⟨⟨k1, k2, k3⟩, k4, k5, k6⟩ := cube_sub_center h3b hα3 hα2
  have c1 : ∀ p ∈ E1, (e p - b) ^ 3 = -b ^ 3 := by
    intro p hp
    simp only [hE1, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [he] using k1
    · simpa [he] using k2
    · simpa [he] using k3
  have c2 : ∀ p ∈ E2, (e p - b) ^ 3 = 8 * b ^ 3 := by
    intro p hp
    simp only [hE2, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [he] using k4
    · rw [show e (-1, 1) = α * triSide - triSide by simp [he]; ring]
      exact k5
    · rw [show e (1, -1) = triSide - α * triSide by simp [he]; ring]
      exact k6
  refine ⟨t, fun ζ ↦ ?_, ?_⟩
  · set W : ℂ := -(ζ ^ 3 / b ^ 3) with hW
    have e1 : ∀ p ∈ E1, Real.log ‖1 - ζ ^ 3 / (e p - b) ^ 3‖ = Real.log ‖1 - W‖ :=
      fun p hp ↦ by rw [c1 p hp, div_neg, hW]
    have e2 : ∀ p ∈ E2, Real.log ‖1 - ζ ^ 3 / (e p - b) ^ 3‖ = Real.log ‖1 + W / 8‖ :=
      fun p hp ↦ by
        rw [c2 p hp, hW]
        congr 2
        ring
    rw [htsum fun x ↦ Real.log ‖1 - ζ ^ 3 / (x - b) ^ 3‖, Finset.sum_congr rfl e1,
      Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const, hcard1, hcard2, nsmul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, mul_add]
  · have e1 : ∀ p ∈ E1, 1 / ‖e p - b‖ ^ 3 = 1 / ‖b‖ ^ 3 := fun p hp ↦ by
      rw [← norm_pow, c1 p hp, norm_neg, norm_pow]
    have e2 : ∀ p ∈ E2, 1 / ‖e p - b‖ ^ 3 = 1 / (8 * ‖b‖ ^ 3) := fun p hp ↦ by
      rw [← norm_pow, c2 p hp, norm_mul, norm_pow, RCLike.norm_ofNat]
    rw [htsum fun x ↦ 1 / ‖x - b‖ ^ 3, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2,
      Finset.sum_const, Finset.sum_const, hcard1, hcard2, nsmul_eq_mul, nsmul_eq_mul]
    ring

/-- A sharper form of `abs_potential_center_add_sub_le`: the three points of the lattice nearest to
`b` and the three points at distance `2 |b|`, for which the cubes of `λ - b` have opposite signs,
are considered together. Here `w = |ζ|³ / |b|³`. -/
theorem abs_potential_center_add_sub_le_sharp {ζ : ℂ} (hζ : ‖ζ‖ ≤ ‖center 6 triSide‖ / 2) {w : ℝ}
    (hw : w = ‖ζ‖ ^ 3 / ‖center 6 triSide‖ ^ 3) :
    |potential triangularLattice (center 6 triSide + ζ) -
        potential triangularLattice (center 6 triSide) - ‖ζ‖ ^ 2 / 4| ≤
      1 / (2 * π) * ((7 / 8 * w + 1 / 8 * w ^ 2) * (1 + (7 / 8 * w + 1 / 8 * w ^ 2)) +
        9 / 8 * (‖ζ‖ ^ 3 * (1 / 3 * ∑' l : triangularLattice,
          1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) - 9 / 8 * w)) := by
  obtain ⟨-, hdiff, hbound⟩ := potential_center_add_sub hζ
  have h : IsParam 6 triSide (exp (π / 3 * I)) := .triangular
  have hd0 := h.pos
  have hd : (triSide : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hb0 : center 6 triSide ≠ 0 := fun h0 ↦ h.center_notMem (h0 ▸ zero_mem_lattice)
  have h3b : 3 * center 6 triSide = triSide + exp (π / 3 * I) * triSide := three_mul_center
  have hα3 : exp (π / 3 * I) ^ 3 = -1 := exp_pi_div_three_pow_three
  have hα2 : exp (π / 3 * I) ^ 2 = exp (π / 3 * I) - 1 := exp_pi_div_three_sq
  change _ = -(1 / (6 * π) * ∑' l : lattice (triSide : ℂ) (exp (π / 3 * I)),
    Real.log ‖1 - ζ ^ 3 / ((l : ℂ) - center 6 triSide) ^ 3‖) at hdiff
  change ∀ l : lattice (triSide : ℂ) (exp (π / 3 * I)),
    ‖Real.log ‖1 - ζ ^ 3 / ((l : ℂ) - center 6 triSide) ^ 3‖‖ ≤
      9 / 8 * ‖ζ‖ ^ 3 * (1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) at hbound
  change _ ≤ 1 / (2 * π) * ((7 / 8 * w + 1 / 8 * w ^ 2) * (1 + (7 / 8 * w + 1 / 8 * w ^ 2)) +
    9 / 8 * (‖ζ‖ ^ 3 * (1 / 3 * ∑' l : lattice (triSide : ℂ) (exp (π / 3 * I)),
      1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) - 9 / 8 * w))
  generalize center 6 triSide = b at hζ hw hdiff hbound hb0 h3b ⊢
  generalize exp (π / 3 * I) = α at h h3b hα3 hα2 hdiff hbound ⊢
  obtain ⟨t, htlog, htf⟩ := exists_triangle_nearest h h3b hα3 hα2
  set g : lattice (triSide : ℂ) α → ℝ :=
    fun l ↦ Real.log ‖1 - ζ ^ 3 / ((l : ℂ) - b) ^ 3‖
  set f : lattice (triSide : ℂ) α → ℝ := fun l ↦ 1 / ‖(l : ℂ) - b‖ ^ 3
  have hfs : Summable f := summable_inv_norm_sub_pow hd h.im_pos _ (by norm_num)
  have hgs : Summable g := Summable.of_norm_bounded (hfs.mul_left (9 / 8 * ‖ζ‖ ^ 3)) hbound
  set W : ℂ := -(ζ ^ 3 / b ^ 3) with hW
  have hWn : ‖W‖ = w := by rw [hW, norm_neg, norm_div, norm_pow, norm_pow, hw]
  have : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hw8 : w ≤ 1 / 8 := by
    rw [hw, div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ (norm_nonneg ζ) hζ 3).trans_eq (by ring)
  have : 0 ≤ w := hWn ▸ norm_nonneg W
  have htg : ∑ l ∈ t, g l = 3 * (Real.log ‖1 - W‖ + Real.log ‖1 + W / 8‖) := htlog ζ
  set y : ℝ := 7 / 8 * w + 1 / 8 * w ^ 2
  have hfirst : |Real.log ‖1 - W‖ + Real.log ‖1 + W / 8‖| ≤ y * (1 + y) := by
    refine abs_log_norm_pair_le (hWn.trans_le hw8) ?_
    rw [hWn]
  have hrest := tsum_of_norm_bounded
    (((hfs.subtype (· ∈ (↑t : Set ↥(lattice (triSide : ℂ) α))ᶜ)).hasSum).mul_left (9 / 8 * ‖ζ‖ ^ 3))
    fun l ↦ hbound l.val
  rw [Real.norm_eq_abs] at hrest
  simp only [Function.comp_def] at hrest
  have hsplit := hgs.sum_add_tsum_compl (s := t)
  have hcompl := hfs.sum_add_tsum_compl (s := t)
  rw [htf] at hcompl
  rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (by positivity), ← hsplit, htg]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
    (le_of_eq (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)])) hrest))
    (by positivity)).trans ?_
  have h9 := mul_le_mul_of_nonneg_left hfirst (by norm_num : (0 : ℝ) ≤ 3)
  refine (mul_le_mul_of_nonneg_left (add_le_add h9 le_rfl) (by positivity)).trans_eq ?_
  rw [← hcompl, hw]
  field_simp
  ring

end VoltageDrop
