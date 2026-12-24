/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Defs

/-!
# The square and the triangular lattice

Elementary facts on the lattices of Sections 2 and 4.1 and on the centres of their cells. See
`blueprint/A_lattice.md`.

The characterisation in Section 4.1 of the roots of unity `α = e^{2πi/q}` that satisfy
`α² = k α + j` with integers `k`, `j` is corrected here: they are those with `q = 3, 4, 6`.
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
theorem zero_mem_lattice : (0 : ℂ) ∈ lattice d α := ⟨0, 0, by simp⟩

/-- A lattice is closed under sums. -/
theorem add_mem_lattice {z w : ℂ} (hz : z ∈ lattice d α) (hw : w ∈ lattice d α) :
    z + w ∈ lattice d α := by
  obtain ⟨m, n, rfl⟩ := hz
  obtain ⟨m', n', rfl⟩ := hw
  exact ⟨m + m', n + n', by push_cast; ring⟩

/-- A lattice is symmetric. -/
theorem neg_mem_lattice_iff {z : ℂ} : -z ∈ lattice d α ↔ z ∈ lattice d α := by
  have h : ∀ w ∈ lattice d α, -w ∈ lattice d α := by
    rintro w ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩
  exact ⟨fun hz ↦ neg_neg z ▸ h _ hz, h z⟩

/-- Translation by a point of the lattice preserves the lattice. -/
theorem add_mem_lattice_iff {z l : ℂ} (hl : l ∈ lattice d α) :
    z + l ∈ lattice d α ↔ z ∈ lattice d α := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_mem_lattice h hl⟩
  simpa using add_mem_lattice h (neg_mem_lattice_iff.2 hl)

/-- A multiple of a lattice is the lattice with the multiple generator. -/
theorem mul_mem_lattice_mul_iff {c z : ℂ} (hc : c ≠ 0) :
    c * z ∈ lattice (c * d) α ↔ z ∈ lattice d α := by
  refine exists_congr fun m ↦ exists_congr fun n ↦ ?_
  rw [show (m : ℂ) * (c * d) + n * (α * (c * d)) = c * (m * d + n * (α * d)) by ring,
    mul_right_inj' hc]

/-- **Section 4.1.** The lattice is invariant under multiplication by `α` precisely when
`α² = k α + j` for some integers `k` and `j`. -/
theorem forall_mul_mem_lattice_iff (hd : d ≠ 0) :
    (∀ z ∈ lattice d α, α * z ∈ lattice d α) ↔ ∃ k j : ℤ, α ^ 2 = k * α + j := by
  have hd' : (d : ℂ) ≠ 0 := hd
  constructor
  · intro h
    obtain ⟨j, k, hjk⟩ := h (α * d) ⟨0, 1, by simp⟩
    refine ⟨k, j, mul_right_cancel₀ hd' ?_⟩
    linear_combination hjk
  · rintro ⟨k, j, hkj⟩ z ⟨m, n, rfl⟩
    refine ⟨n * j, m + n * k, ?_⟩
    push_cast
    linear_combination (n : ℂ) * d * hkj

/-- **Section 4.1**, corrected: the root of unity `α = e^{2πi/q}`, `q ≥ 3`, satisfies an identity
`α² = k α + j` with integers `k` and `j` precisely when `q` is `3`, `4` or `6`. -/
theorem exists_sq_eq_iff {q : ℕ} (hq : 3 ≤ q) :
    (∃ k j : ℤ, exp (2 * π * I / q) ^ 2 = k * exp (2 * π * I / q) + j) ↔
      q = 3 ∨ q = 4 ∨ q = 6 := by
  set θ : ℝ := 2 * π / q with hθ
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hθ0 : 0 < θ := by positivity
  have hθπ : θ < π := by
    rw [hθ, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have hexp : exp (2 * π * I / q) = Real.cos θ + Real.sin θ * I := by
    rw [ofReal_cos, ofReal_sin, ← exp_mul_I, hθ]
    push_cast
    ring_nf
  have key : (∃ k j : ℤ, exp (2 * π * I / q) ^ 2 = k * exp (2 * π * I / q) + j) ↔
      ∃ k : ℤ, 2 * Real.cos θ = k := by
    rw [hexp]
    constructor
    · rintro ⟨k, j, h⟩
      refine ⟨k, mul_right_cancel₀ hsin ?_⟩
      have := congrArg Complex.im h
      simp only [pow_two, add_im, mul_im, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        intCast_re, intCast_im] at this
      linear_combination this
    · rintro ⟨k, hk⟩
      refine ⟨k, -1, ?_⟩
      have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      have h2 : (k : ℂ) = 2 * Real.cos θ := by exact_mod_cast hk.symm
      rw [h2, Int.cast_neg, Int.cast_one]
      linear_combination (Real.sin θ : ℂ) ^ 2 * I_sq - h1
  rw [key]
  constructor
  · rintro ⟨k, hk⟩
    by_contra hcon
    rcases (by omega : q = 5 ∨ 7 ≤ q) with h5 | h7
    · have hθ5 : θ = 2 * π / 5 := by rw [hθ, h5]; norm_num
      have h1 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by rw [hθ5]; linarith [Real.pi_pos]⟩
      have h2 : Real.cos θ < Real.cos (π / 3) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθπ.le
          (by rw [hθ5]; linarith [Real.pi_pos])
      rw [Real.cos_pi_div_three] at h2
      have h3 : (0 : ℝ) < k := by linarith
      have h4 : (k : ℝ) < 1 := by linarith
      norm_cast at h3 h4
      omega
    · have h7' : (7 : ℝ) ≤ q := by exact_mod_cast h7
      have h1 : θ < π / 3 := by
        rw [hθ, div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have h2 : Real.cos (π / 3) < Real.cos θ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]) h1
      have h2' : Real.cos θ < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0
      rw [Real.cos_pi_div_three] at h2
      rw [Real.cos_zero] at h2'
      have h3 : (1 : ℝ) < k := by linarith
      have h4 : (k : ℝ) < 2 := by linarith
      norm_cast at h3 h4
      omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨-1, ?_⟩
      rw [show θ = π - π / 3 by rw [hθ]; push_cast; ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      norm_num
    · refine ⟨0, ?_⟩
      rw [show θ = π / 2 by rw [hθ]; push_cast; ring, Real.cos_pi_div_two]
      norm_num
    · refine ⟨1, ?_⟩
      rw [show θ = π / 3 by rw [hθ]; push_cast; ring, Real.cos_pi_div_three]
      norm_num

end General

/-! ## The two lattices of (4.3) -/

/-- `e^{πi/3} = 1/2 + (√3/2) i`. -/
theorem exp_pi_div_three_mul_I : exp (π / 3 * I) = 1 / 2 + √3 / 2 * I := by
  rw [show (π : ℂ) / 3 = ((π / 3 : ℝ) : ℂ) by push_cast; ring, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

/-- `Im α = √3 / 2`. -/
theorem im_exp_pi_div_three : (exp (π / 3 * I)).im = √3 / 2 := by
  rw [exp_pi_div_three_mul_I]
  simp

/-- `d₂² = 2 / √3`. -/
theorem triSide_sq : triSide ^ 2 = 2 / √3 := by
  rw [triSide, div_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    Real.sqrt_eq_rpow]
  norm_num

/-- `d₃` is positive. -/
theorem hexSide_pos : 0 < hexSide := by unfold hexSide; positivity

/-- `d₃ = √(2/3) d₂`. -/
theorem hexSide_eq : hexSide = √(2 / 3) * triSide := by
  have h27 : (27 : ℝ) ^ (1 / 4 : ℝ) = √3 * 3 ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num),
      show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have : (0 : ℝ) < 3 ^ (1 / 4 : ℝ) := by positivity
  rw [hexSide, triSide, h27, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  rw [sq, h2]

/-- `d₃² = 4 / (3√3)`. -/
theorem hexSide_sq : hexSide ^ 2 = 4 / (3 * √3) := by
  rw [hexSide_eq, mul_pow, Real.sq_sqrt (by norm_num), triSide_sq]
  field_simp
  ring

/-- `d₃ < 1`. -/
theorem hexSide_lt_one : hexSide < 1 := by
  have h3 : (3 / 2 : ℝ) ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
  have h : hexSide ^ 2 < 1 ^ 2 := by
    rw [hexSide_sq, div_lt_iff₀ (by positivity)]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h

/-- The exponent `q` is at least `4`. -/
theorem IsParam.four_le (h : IsParam q d α) : 4 ≤ q := by
  cases h <;> norm_num

/-- The side is positive. -/
theorem IsParam.pos (h : IsParam q d α) : 0 < d := by
  cases h
  · exact one_pos
  · unfold triSide
    positivity

/-- The side is at least `1`. -/
theorem IsParam.one_le (h : IsParam q d α) : 1 ≤ d := by
  have h0 := h.pos
  cases h
  · exact le_rfl
  · refine (one_le_sq_iff₀ h0.le).1 ?_
    rw [triSide_sq, one_le_div (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- `α = e^{2πi/q}`. -/
theorem IsParam.eq_exp (h : IsParam q d α) : α = exp (2 * π * I / q) := by
  cases h
  · rw [show 2 * (π : ℂ) * I / ((4 : ℕ) : ℂ) = π / 2 * I by push_cast; ring,
      exp_pi_div_two_mul_I]
  · congr 1
    push_cast
    ring

/-- `α` is a primitive root of unity of order `q`. -/
theorem IsParam.isPrimitiveRoot (h : IsParam q d α) : IsPrimitiveRoot α q := by
  rw [h.eq_exp]
  exact Complex.isPrimitiveRoot_exp q (by have := h.four_le; omega)

/-- `α` has modulus `1`. -/
theorem IsParam.norm_eq_one (h : IsParam q d α) : ‖α‖ = 1 :=
  h.isPrimitiveRoot.norm'_eq_one (by have := h.four_le; omega)

/-- `α` is not zero. -/
theorem IsParam.ne_zero (h : IsParam q d α) : α ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)

/-- `α` is in the upper half-plane. -/
theorem IsParam.im_pos (h : IsParam q d α) : 0 < α.im := by
  cases h
  · simp
  · rw [exp_pi_div_three_mul_I]
    simp

/-- The cells of the two lattices have area `1`. -/
theorem IsParam.sq_mul_im (h : IsParam q d α) : d ^ 2 * α.im = 1 := by
  cases h
  · simp
  · rw [exp_pi_div_three_mul_I, triSide_sq]
    have : √3 ≠ 0 := by positivity
    simp

/-- `α² - 1 = 2 i (Im α) α`. For the triangular lattice this is the identity `α² - 1 = √3 i α` of
the proof of Lemma 1. -/
theorem IsParam.sq_sub_one (h : IsParam q d α) : α ^ 2 - 1 = 2 * I * α.im * α := by
  have h1 : α * conj α = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, h.norm_eq_one]
    norm_num
  have h2 : α - conj α = 2 * α.im * I := by
    rw [sub_conj]
    push_cast
    ring
  linear_combination h1 + α * h2

/-- The first identity of (4.10). -/
theorem IsParam.sum_inv_pow (h : IsParam q d α) :
    ∑ k ∈ Finset.range q, (α ^ k)⁻¹ = 0 := by
  simp_rw [← inv_pow]
  exact h.isPrimitiveRoot.inv.geom_sum_eq_zero (by have := h.four_le; omega)

/-- The second identity of (4.10). -/
theorem IsParam.sum_inv_pow_two_mul (h : IsParam q d α) :
    ∑ k ∈ Finset.range q, (α ^ (2 * k))⁻¹ = 0 := by
  have hq := h.four_le
  have h2 : (α ^ 2)⁻¹ ≠ 1 := by
    rw [Ne, inv_eq_one]
    exact h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt two_ne_zero (by omega)
  have h3 : ((α ^ 2)⁻¹) ^ q = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, h.isPrimitiveRoot.pow_eq_one, one_pow, inv_one]
  simp_rw [pow_mul, ← inv_pow (α ^ 2)]
  rw [geom_sum_eq h2, h3, sub_self, zero_div]

/-- The two lattices are invariant under multiplication by `α`. -/
theorem IsParam.mul_mem_iff (h : IsParam q d α) {z : ℂ} :
    α * z ∈ lattice d α ↔ z ∈ lattice d α := by
  have hd : (d : ℝ) ≠ 0 := h.pos.ne'
  have hsq : ∃ k j : ℤ, α ^ 2 = k * α + j := by
    cases h
    · exact ⟨0, -1, by simp⟩
    · refine ⟨1, -1, ?_⟩
      have h3 : (√3 : ℂ) ^ 2 = 3 := by
        exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      rw [exp_pi_div_three_mul_I]
      push_cast
      linear_combination (I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * I_sq
  have hcl : ∀ w ∈ lattice d α, α * w ∈ lattice d α :=
    (forall_mul_mem_lattice_iff (by exact_mod_cast hd)).2 hsq
  refine ⟨fun hz ↦ ?_, hcl z⟩
  have hpow : ∀ n : ℕ, α ^ n * (α * z) ∈ lattice d α := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact hcl _ ih
  have hq : α ^ (q - 1) * α = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by have := h.four_le; omega),
      h.isPrimitiveRoot.pow_eq_one]
  have := hpow (q - 1)
  rwa [← mul_assoc, hq, one_mul] at this

/-- The two lattices are invariant under multiplication by the powers of `α`. -/
theorem IsParam.pow_mul_mem_iff (h : IsParam q d α) (n : ℕ) {z : ℂ} :
    α ^ n * z ∈ lattice d α ↔ z ∈ lattice d α := by
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, h.mul_mem_iff, ih]

/-- The two lattices are invariant under conjugation. -/
theorem IsParam.conj_mem_iff (h : IsParam q d α) {z : ℂ} :
    conj z ∈ lattice d α ↔ z ∈ lattice d α := by
  have hcl : ∀ w ∈ lattice d α, conj w ∈ lattice d α := by
    rintro w ⟨m, n, rfl⟩
    cases h
    · exact ⟨m, -n, by simp [conj_I]⟩
    · refine ⟨m + n, -n, ?_⟩
      have hα : conj (exp (π / 3 * I)) = 1 - exp (π / 3 * I) := by
        rw [exp_pi_div_three_mul_I]
        simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
        ring
      simp only [map_add, map_mul, map_intCast, conj_ofReal, hα]
      push_cast
      ring
  exact ⟨fun hz ↦ conj_conj z ▸ hcl _ hz, hcl z⟩

/-- The points of the lattice different from the origin have modulus at least `d`. -/
theorem IsParam.le_norm (h : IsParam q d α) {l : ℂ} (hl : l ∈ lattice d α) (h0 : l ≠ 0) :
    d ≤ ‖l‖ := by
  obtain ⟨m, n, rfl⟩ := hl
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact h0 (by simp [hc.1, hc.2])
  have hd := h.pos
  refine (sq_le_sq₀ hd.le (norm_nonneg _)).1 ?_
  rw [show (m : ℂ) * d + n * (α * d) = (m + n * α) * d by ring, norm_mul, mul_pow, norm_real,
    Real.norm_of_nonneg hd.le]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  rw [← normSq_eq_norm_sq, normSq_apply]
  have hsq : 0 < m ^ 2 + n ^ 2 := by
    rcases hmn with hm | hn
    · have := sq_pos_of_ne_zero hm
      positivity
    · have := sq_pos_of_ne_zero hn
      positivity
  cases h
  · have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by exact_mod_cast Int.add_one_le_iff.2 hsq
    simp only [add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    linarith
  · have h2 : 0 < m ^ 2 + m * n + n ^ 2 := by
      nlinarith [sq_nonneg (m + n)]
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 + m * n + (n : ℝ) ^ 2 := by
      exact_mod_cast Int.add_one_le_iff.2 h2
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [exp_pi_div_three_mul_I]
    simp only [one_div, add_re, intCast_re, mul_re, inv_re, re_ofNat, normSq_ofNat,
      div_self_mul_self',
      div_ofNat_re, ofReal_re, I_re, mul_zero, div_ofNat_im, ofReal_im, zero_div, I_im, mul_one,
      sub_self, add_zero, intCast_im, add_im, inv_im, im_ofNat, neg_zero, mul_im, zero_add,
      zero_mul,
      sub_zero]
    linear_combination h1 - (n : ℝ) ^ 2 / 4 * h3

/-- Every point of the plane is at distance at most `d` from the lattice. -/
theorem IsParam.exists_norm_sub_le (h : IsParam q d α) (z : ℂ) :
    ∃ l ∈ lattice d α, ‖z - l‖ ≤ d := by
  have hd := h.pos
  have him := h.im_pos
  set y : ℝ := z.im / (d * α.im) with hy
  set x : ℝ := z.re / d - y * α.re with hx
  have hz : z = (x + y * α) * d := by
    apply Complex.ext
    · simp only [mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, hx]
      field_simp
      ring
    · simp only [mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, hy]
      field_simp
      ring
  refine ⟨round x * d + round y * (α * d), ⟨_, _, rfl⟩, ?_⟩
  have e : z - (round x * d + round y * (α * d)) =
      (((x - round x : ℝ) : ℂ) + ((y - round y : ℝ) : ℂ) * α) * d := by
    rw [hz]
    push_cast
    ring
  rw [e, norm_mul, norm_real d, Real.norm_of_nonneg hd.le]
  refine mul_le_of_le_one_left hd.le ((norm_add_le _ _).trans ?_)
  rw [norm_mul, h.norm_eq_one, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_sub_round x, abs_sub_round y]

/-- A bounded set contains finitely many points of the lattice. -/
theorem IsParam.finite_inter_closedBall (h : IsParam q d α) (R : ℝ) :
    (lattice d α ∩ closedBall 0 R).Finite := by
  have hd := h.pos
  have him := h.im_pos
  set N : ℤ := ⌈R / (d * α.im)⌉
  set M : ℤ := ⌈(R + N * d) / d⌉
  refine (((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-N) N)).image
    fun p : ℤ × ℤ ↦ (p.1 : ℂ) * d + p.2 * (α * d)).subset ?_
  rintro l ⟨⟨m, n, rfl⟩, hl⟩
  rw [mem_closedBall_zero_iff] at hl
  refine ⟨(m, n), ?_, rfl⟩
  have hn : |(n : ℝ)| ≤ N := by
    refine le_trans ?_ (Int.le_ceil _)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans hl)
    rw [show ((m : ℂ) * d + n * (α * d)).im = n * (d * α.im) by
      simp only [add_im, mul_im, mul_re, intCast_re, intCast_im, ofReal_re, ofReal_im]
      ring, abs_mul,
      abs_of_pos (mul_pos hd him)]
  have hm : |(m : ℝ)| ≤ M := by
    refine le_trans ?_ (Int.le_ceil _)
    rw [le_div_iff₀ hd]
    have h1 : ‖(m : ℂ) * d‖ = |(m : ℝ)| * d := by
      rw [norm_mul, norm_intCast, norm_real, Real.norm_of_nonneg hd.le]
    have h2 : ‖(n : ℂ) * (α * d)‖ = |(n : ℝ)| * d := by
      rw [norm_mul, norm_mul, h.norm_eq_one, one_mul, norm_intCast, norm_real,
        Real.norm_of_nonneg hd.le]
    have h3 := norm_sub_le ((m : ℂ) * d + n * (α * d)) (n * (α * d))
    rw [add_sub_cancel_right, h1, h2] at h3
    exact h3.trans (add_le_add hl (mul_le_mul_of_nonneg_right hn hd.le))
  exact ⟨abs_le.1 (by exact_mod_cast hm), abs_le.1 (by exact_mod_cast hn)⟩

/-! ## The centres -/

/-- The point `(d / 2)(1 + i tan (π / q))`: the centre `b_s = (1 + i) / 2` of a square of the square
lattice, or the centre `b_t = e^{πi/6} d / √3` of a triangle of the triangular lattice. -/
def center (q : ℕ) (d : ℝ) : ℂ := d / 2 * (1 + Real.tan (π / q) * I)

/-- The centre in Cartesian form. -/
private theorem center_eq (q : ℕ) (d : ℝ) :
    center q d = ((d / 2 : ℝ) : ℂ) + ((d / 2 * Real.tan (π / q) : ℝ) : ℂ) * I := by
  rw [center, ofReal_mul, ofReal_div, ofReal_ofNat]
  ring

/-- The real part of the centre is `d / 2`. -/
theorem re_center (q : ℕ) (d : ℝ) : (center q d).re = d / 2 := by
  rw [center_eq, add_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero]

/-- The imaginary part of the centre is `(d / 2) tan (π / q)`. -/
theorem im_center (q : ℕ) (d : ℝ) : (center q d).im = d / 2 * Real.tan (π / q) := by
  rw [center_eq, add_im, im_ofReal_mul, ofReal_im, I_im, mul_one, zero_add]

/-- The imaginary part of the centre of a triangle is `d / (2√3)`. -/
private theorem center_six_im (d : ℝ) : (center 6 d).im = d / 2 * (√3)⁻¹ := by
  rw [im_center, Nat.cast_ofNat, Real.tan_pi_div_six, one_div]

/-- The centre of the square. -/
theorem center_four : center 4 1 = (1 + I) / 2 := by
  rw [center, Nat.cast_ofNat, Real.tan_pi_div_four]
  push_cast
  ring

/-- The centre of the triangle. -/
theorem center_six : center 6 d = 1 / √3 * exp (π / 6 * I) * d := by
  have h3 : (√3 : ℂ) ≠ 0 := by
    exact_mod_cast (show √3 ≠ 0 by positivity)
  have he : exp (π / 6 * I) = √3 / 2 + 1 / 2 * I := by
    rw [show (π : ℂ) / 6 = ((π / 6 : ℝ) : ℂ) by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast
    ring
  rw [center, Nat.cast_ofNat, Real.tan_pi_div_six, he]
  push_cast
  field_simp

/-- `|b_s|² = 1 / 2`. -/
theorem norm_center_four_sq : ‖center 4 1‖ ^ 2 = 1 / 2 := by
  rw [center_four, ← normSq_eq_norm_sq, normSq_apply]
  norm_num

/-- `|b_t|² = 2 / (3√3)`. -/
theorem norm_center_six_sq : ‖center 6 triSide‖ ^ 2 = 2 / (3 * √3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  rw [← normSq_eq_norm_sq, normSq_apply, re_center, center_six_im]
  field_simp
  rw [triSide_sq, h3]
  field_simp
  rw [h3]
  norm_num

/-- The centre is not a point of the lattice. -/
theorem IsParam.center_notMem (h : IsParam q d α) : center q d ∉ lattice d α := by
  rintro ⟨m, n, hmn⟩
  have him := congrArg Complex.im hmn
  cases h
  · rw [center_four] at him
    rw [show ((1 + I) / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I by push_cast; ring]
      at him
    simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, intCast_re, intCast_im, I_re,
      I_im, ofReal_one, one_re, one_im] at him
    have h1 : (2 : ℝ) * n = 1 := by linarith
    norm_cast at h1
    omega
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h0 : √3 ≠ 0 := by positivity
    have hs : triSide ≠ 0 := IsParam.triangular.pos.ne'
    rw [exp_pi_div_three_mul_I, center_six_im] at him
    simp only [one_div, add_im, mul_im, intCast_re, ofReal_im, mul_zero, intCast_im, ofReal_re,
      zero_mul, add_zero, add_re, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', mul_re,
      div_ofNat_re, I_re, div_ofNat_im, zero_div, I_im, mul_one, sub_self, inv_im, im_ofNat,
      neg_zero, zero_add, sub_zero] at him
    field_simp at him
    rw [h3] at him
    have h1 : (3 : ℝ) * n = 1 := by linarith
    norm_cast at h1
    omega

/-- The conjugate of the centre is `α⁻¹` times the centre. -/
theorem IsParam.mul_conj_center (h : IsParam q d α) :
    α * conj (center q d) = center q d := by
  cases h
  · rw [center_four]
    simp only [map_div₀, map_add, map_one, conj_I, map_ofNat]
    linear_combination (-1 / 2 : ℂ) * I_sq
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h0 : √3 ≠ 0 := by positivity
    rw [exp_pi_div_three_mul_I]
    apply Complex.ext
    · simp only [one_div, mul_re, add_re, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self',
        div_ofNat_re, ofReal_re, I_re, mul_zero, div_ofNat_im, ofReal_im, zero_div, I_im, mul_one,
        sub_self, add_zero, conj_re, re_center, add_im, inv_im, im_ofNat, neg_zero, mul_im,
        zero_add, conj_im, center_six_im, mul_neg, sub_neg_eq_add]
      field_simp
      ring
    · simp only [one_div, mul_im, add_re, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self',
      mul_re,
        div_ofNat_re, ofReal_re, I_re, mul_zero, div_ofNat_im, ofReal_im, zero_div, I_im, mul_one,
        sub_self, add_zero, conj_im, center_six_im, mul_neg, add_im, inv_im, im_ofNat, neg_zero,
        zero_add, conj_re, re_center]
      field_simp
      linear_combination (triSide : ℂ).re * h3

/-- Twice the centre of a square is a point of the lattice. -/
theorem two_mul_center_four_mem : 2 * center 4 1 ∈ squareLattice :=
  ⟨1, 1, by rw [center_four]; push_cast; ring⟩

/-- Three times the centre of a triangle is the sum of the two periods. -/
theorem three_mul_center_six :
    3 * center 6 triSide = triSide + exp (π / 3 * I) * triSide := by
  have h3 : (√3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 : (√3 : ℂ) ≠ 0 := by
    exact_mod_cast (show √3 ≠ 0 by positivity)
  rw [center, Nat.cast_ofNat, Real.tan_pi_div_six, exp_pi_div_three_mul_I]
  push_cast
  field_simp
  linear_combination (-(I * triSide)) * h3

/-- Three times the centre of a triangle is a point of the lattice. -/
theorem three_mul_center_six_mem : 3 * center 6 triSide ∈ triangularLattice :=
  ⟨1, 1, by rw [three_mul_center_six, Int.cast_one, one_mul, one_mul]⟩

end VoltageDrop
