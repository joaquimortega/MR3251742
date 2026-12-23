/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Region
public import VoltageDrop.Lattice.Basic

/-!
# The hexagonal arrangement: the lattices `BR` and `R`

See `blueprint/H_hexagon.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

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

/-- `d₃` is positive. -/
theorem hexSide_pos : 0 < hexSide := by unfold hexSide; positivity

/-- `√(3/2) d₃ = d₂`. -/
theorem sqrt_mul_hexSide : √(3 / 2) * hexSide = triSide := by
  rw [hexSide_eq, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  norm_num

/-- The number `√2 β` is not zero. -/
theorem kappa_ne : (√2 : ℂ) * exp (π / 6 * I) ≠ 0 :=
  mul_ne_zero (by simp) (exp_ne_zero _)

/-- `α = e^{πi/3}` in Cartesian form. -/
private lemma alpha_eq : exp (π / 3 * I) = 1 / 2 + (√3 / 2 : ℝ) * I := by
  have h : (π / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- `√3 β = 1 + α`. -/
theorem sqrt_three_mul_beta : (√3 : ℂ) * exp (π / 6 * I) = 1 + exp (π / 3 * I) := by
  have h : (π / 6 : ℂ) = ((π / 6 : ℝ) : ℂ) := by push_cast; ring
  have h3 : (√3 : ℂ) * √3 = 3 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [alpha_eq, h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  push_cast
  linear_combination (1 / 2 : ℂ) * h3

/-- `α² = α - 1`. -/
theorem alpha_sq : exp (π / 3 * I) ^ 2 = exp (π / 3 * I) - 1 := by
  have h3 : (√3 : ℂ) * √3 = 3 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [alpha_eq]
  push_cast
  linear_combination (I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * I_sq

/-- The coordinates in the basis `1`, `α` are unique. -/
private lemma int_coord {a b c e : ℤ}
    (h : (a : ℂ) + b * exp (π / 3 * I) = c + e * exp (π / 3 * I)) : a = c ∧ b = e := by
  have hb : b = e := by
    rw [alpha_eq] at h
    simpa using congrArg Complex.im h
  subst hb
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

/-- The generator of `R` is `(1 + α) d₃`. -/
private lemma redGen_eq :
    (√3 : ℂ) * hexSide * exp (π / 6 * I) = (1 + exp (π / 3 * I)) * hexSide := by
  rw [← sqrt_three_mul_beta]; ring

/-- The point of `R` with coordinates `m'`, `n'`. -/
private lemma red_point (m n : ℤ) :
    (m : ℂ) * ((√3 : ℂ) * hexSide * exp (π / 6 * I)) +
        n * (exp (π / 3 * I) * ((√3 : ℂ) * hexSide * exp (π / 6 * I))) =
      ((m - n : ℤ) : ℂ) * hexSide + ((m + 2 * n : ℤ) : ℂ) * (exp (π / 3 * I) * hexSide) := by
  rw [redGen_eq]
  push_cast
  linear_combination (n : ℂ) * hexSide * alpha_sq

/-- In the coordinates of `BR`, the points of `R` are those with `m ≡ n` modulo `3`. -/
private lemma mem_red_coord (m n : ℤ) :
    (m : ℂ) * hexSide + n * (exp (π / 3 * I) * hexSide) ∈ redLattice ↔ 3 ∣ m - n := by
  constructor
  · rintro ⟨m', n', h⟩
    rw [red_point] at h
    have hd : (hexSide : ℂ) ≠ 0 := ofReal_ne_zero.2 hexSide_pos.ne'
    have h' : (m : ℂ) + n * exp (π / 3 * I) =
        ((m' - n' : ℤ) : ℂ) + ((m' + 2 * n' : ℤ) : ℂ) * exp (π / 3 * I) :=
      mul_right_cancel₀ hd (by linear_combination h)
    obtain ⟨h1, h2⟩ := int_coord h'
    omega
  · rintro ⟨k, hk⟩
    refine ⟨m + -k, -k, ?_⟩
    rw [red_point, show m + -k - -k = m by ring, show m + -k + 2 * -k = n by omega]

/-- `BR = √(2/3) Λ`, with `Λ` the triangular lattice of (4.3). -/
theorem mem_blackRed_iff {z : ℂ} :
    z ∈ lattice hexSide (exp (π / 3 * I)) ↔ (√(3 / 2) : ℝ) * z ∈ triangularLattice := by
  have hc : ((√(3 / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [triangularLattice, ← sqrt_mul_hexSide, ofReal_mul]
  exact (mul_mem_lattice_mul_iff hc).symm

/-- `R = √2 β Λ`, with `β = e^{πi/6}`. -/
theorem mem_redLattice_iff {z : ℂ} :
    z ∈ redLattice ↔ z / (√2 * exp (π / 6 * I)) ∈ triangularLattice := by
  have h3 : √3 * hexSide = √2 * triSide := by
    rw [hexSide_eq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have h3' : (√3 : ℂ) * hexSide = √2 * triSide := by exact_mod_cast h3
  have hgen : (√3 : ℂ) * hexSide * exp (π / 6 * I) = (√2 * exp (π / 6 * I)) * triSide := by
    rw [h3']; ring
  rw [redLattice, triangularLattice, hgen,
    ← mul_mem_lattice_mul_iff (d := (triSide : ℂ)) kappa_ne, mul_div_cancel₀ z kappa_ne]

/-- `R` is contained in `BR`. -/
theorem redLattice_subset : redLattice ⊆ lattice hexSide (exp (π / 3 * I)) := by
  rintro z ⟨m, n, rfl⟩
  exact ⟨m - n, m + 2 * n, red_point m n⟩

/-- The origin is the centre of a hexagon. -/
theorem zero_mem_redLattice : (0 : ℂ) ∈ redLattice := by
  exact zero_mem_lattice

/-- The point `d₃` is a vertex of a hexagon. -/
theorem hexSide_mem_hexagonalVertices : (hexSide : ℂ) ∈ hexagonalVertices := by
  refine ⟨⟨1, 0, by simp⟩, fun h ↦ ?_⟩
  have h' := (mem_red_coord 1 0).1 (by simpa using h)
  omega

/-- `b_t = d₂ (1 + α) / 3`. -/
theorem center_eq_alpha :
    center 6 triSide = (1 + exp (π / 3 * I)) * triSide / 3 := by
  have h3 : (√3 : ℂ) * √3 = 3 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : (√3 : ℂ) ≠ 0 := by simp
  rw [center_six, ← sqrt_three_mul_beta]
  field_simp
  linear_combination -(triSide : ℂ) * h3

/-- `d₃ = √2 β (d₂ - b_t)`. -/
theorem hexSide_eq_kappa_mul :
    (hexSide : ℂ) = (√2 * exp (π / 6 * I)) * (triSide - center 6 triSide) := by
  have h3 : √3 * hexSide = √2 * triSide := by
    rw [hexSide_eq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have h3' : (√3 : ℂ) * hexSide = √2 * triSide := by exact_mod_cast h3
  have h : (√2 : ℂ) * exp (π / 6 * I) * triSide = (1 + exp (π / 3 * I)) * hexSide := by
    rw [← sqrt_three_mul_beta]
    linear_combination -exp (π / 6 * I) * h3'
  rw [center_eq_alpha]
  linear_combination (hexSide / 3 : ℂ) * alpha_sq - ((2 - exp (π / 3 * I)) / 3) * h

/-- The vertices of the hexagons are the centres of the triangles of the lattice `R`. -/
theorem center_mem_of_mem_hexagonalVertices {a : ℂ} (ha : a ∈ hexagonalVertices) :
    a / (√2 * exp (π / 6 * I)) - center 6 triSide ∈ triangularLattice ∨
      a / (√2 * exp (π / 6 * I)) + center 6 triSide ∈ triangularLattice := by
  obtain ⟨⟨m, n, rfl⟩, hred⟩ := ha
  have h3 : ¬3 ∣ m - n := fun h ↦ hred ((mem_red_coord m n).2 h)
  have hb := center_eq_alpha
  have key : (m * hexSide + n * (exp (π / 3 * I) * hexSide)) / (√2 * exp (π / 6 * I)) =
      m * triSide + ((n - m : ℤ) : ℂ) * center 6 triSide := by
    rw [div_eq_iff kappa_ne, hexSide_eq_kappa_mul, hb]
    push_cast
    linear_combination -(n * triSide * (√2 * exp (π / 6 * I)) / 3 : ℂ) * alpha_sq
  rw [key]
  obtain ⟨k, hk | hk⟩ : ∃ k, n - m = 3 * k + 1 ∨ n - m = 3 * k - 1 :=
    ⟨(n - m + 1) / 3, by omega⟩
  · refine Or.inl ⟨m + k, k, ?_⟩
    rw [hk, hb]; push_cast; ring
  · refine Or.inr ⟨m + k, k, ?_⟩
    rw [hk, hb]; push_cast; ring

/-- The set of vertices is invariant under translation by the points of `R`. -/
theorem add_mem_hexagonalVertices_iff {z l : ℂ} (hl : l ∈ redLattice) :
    z + l ∈ hexagonalVertices ↔ z ∈ hexagonalVertices := by
  rw [hexagonalVertices, Set.mem_sdiff, Set.mem_sdiff, add_mem_lattice_iff (redLattice_subset hl),
    redLattice, add_mem_lattice_iff hl]

/-- The set of vertices is locally finite. -/
theorem locFinite_hexagonalVertices : LocFinite hexagonalVertices := by
  intro R
  have hc : ((√(3 / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  refine ((IsParam.triangular.finite_inter_closedBall (√(3 / 2) * R)).preimage
    (mul_right_injective₀ hc).injOn).subset fun z hz ↦ ?_
  refine ⟨mem_blackRed_iff.1 hz.1.1, ?_⟩
  have h := mem_closedBall_zero_iff.1 hz.2
  rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr

/-- A point of `BR` different from the origin has modulus at least `d₃`. -/
theorem hexSide_le_norm_of_mem {z : ℂ} (hz : z ∈ lattice hexSide (exp (π / 3 * I)))
    (h0 : z ≠ 0) : hexSide ≤ ‖z‖ := by
  have hc : (0 : ℝ) < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
  have h := IsParam.triangular.le_norm (mem_blackRed_iff.1 hz)
    (mul_ne_zero (ofReal_ne_zero.2 hc.ne') h0)
  rw [← sqrt_mul_hexSide, norm_mul, norm_real, Real.norm_of_nonneg hc.le] at h
  exact le_of_mul_le_mul_left h hc

/-- The distance between two vertices is at least `d₃`. -/
theorem hexSide_le_norm_sub {a b : ℂ} (ha : a ∈ hexagonalVertices) (hb : b ∈ hexagonalVertices)
    (hab : a ≠ b) : hexSide ≤ ‖a - b‖ := by
  refine hexSide_le_norm_of_mem ?_ (sub_ne_zero.2 hab)
  rw [sub_eq_add_neg]
  exact add_mem_lattice ha.1 (neg_mem_lattice_iff.2 hb.1)

/-- The vertices are at distance at least `d₃` from the centres of the hexagons. -/
theorem hexSide_le_norm {a l : ℂ} (ha : a ∈ hexagonalVertices) (hl : l ∈ redLattice) :
    hexSide ≤ ‖a - l‖ := by
  refine hexSide_le_norm_of_mem ?_ (sub_ne_zero.2 fun h ↦ ha.2 (h ▸ hl))
  rw [sub_eq_add_neg]
  exact add_mem_lattice ha.1 (neg_mem_lattice_iff.2 (redLattice_subset hl))

/-- The constant `hexCubicConst` in terms of the lattice of (4.3). -/
theorem hexCubicConst_eq :
    hexCubicConst = 1 / (√2) ^ 3 *
      (1 / 3 * ∑' l : triangularLattice, 1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) := by
  set κ : ℂ := √2 * exp (π / 6 * I) with hκ
  have hnorm : ‖κ‖ = √2 := by
    have h : (π / 6 : ℂ) = ((π / 6 : ℝ) : ℂ) := by push_cast; ring
    rw [hκ, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h,
      norm_exp_ofReal_mul_I, mul_one]
  have hκ0 : κ ≠ 0 := kappa_ne
  have hT : (triSide : ℂ) ∈ triangularLattice := ⟨1, 0, by simp⟩
  have hsub : ∀ w : ℂ, (triSide : ℂ) - w ∈ triangularLattice ↔ w ∈ triangularLattice := by
    intro w
    rw [sub_eq_neg_add, triangularLattice, add_mem_lattice_iff hT, neg_mem_lattice_iff]
  have hred : ∀ w : ℂ, κ * w ∈ redLattice ↔ w ∈ triangularLattice := by
    intro w
    rw [mem_redLattice_iff, ← hκ, mul_div_cancel_left₀ w hκ0]
  let e : triangularLattice ≃ redLattice :=
    { toFun := fun l ↦ ⟨κ * (triSide - l), (hred _).2 ((hsub _).2 l.property)⟩
      invFun := fun r ↦ ⟨triSide - r / κ,
        (hsub _).2 ((hred _).1 (by rw [mul_div_cancel₀ _ hκ0]; exact r.property))⟩
      left_inv := fun l ↦ by
        ext
        change (triSide : ℂ) - κ * (triSide - l) / κ = l
        rw [mul_div_cancel_left₀ _ hκ0, sub_sub_cancel]
      right_inv := fun r ↦ by
        ext
        change κ * (triSide - (triSide - (r : ℂ) / κ)) = r
        rw [sub_sub_cancel, mul_div_cancel₀ _ hκ0] }
  have hterm : ∀ l : triangularLattice, 1 / ‖(e l : ℂ) - hexSide‖ ^ 3 =
      1 / √2 ^ 3 * (1 / ‖(l : ℂ) - center 6 triSide‖ ^ 3) := by
    intro l
    have h : (e l : ℂ) - hexSide = κ * (center 6 triSide - l) := by
      rw [hexSide_eq_kappa_mul, ← hκ]
      change κ * (triSide - l) - κ * (triSide - center 6 triSide) = _
      ring
    rw [h, norm_mul, hnorm, norm_sub_rev, mul_pow, one_div_mul_one_div]
  rw [hexCubicConst, ← e.tsum_eq]
  simp only [hterm]
  rw [tsum_mul_left]
  ring

/-- `d₂² = 2 / √3`. -/
theorem triSide_sq : triSide ^ 2 = 2 / √3 := by
  have h4 : (3 ^ (1 / 4 : ℝ) : ℝ) ^ 2 = √3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  rw [triSide, div_pow, Real.sq_sqrt (by norm_num), h4]

/-- `d₃² = 4 / (3√3)`. -/
theorem hexSide_sq : hexSide ^ 2 = 4 / (3 * √3) := by
  rw [hexSide_eq, mul_pow, Real.sq_sqrt (by norm_num), triSide_sq]
  field_simp
  ring

/-- `|b_t| = d₃ / √2`. -/
theorem norm_center_eq : ‖center 6 triSide‖ = hexSide / √2 := by
  have h := hexSide_pos
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_center_six_sq, div_pow, hexSide_sq, Real.sq_sqrt (by norm_num)]
  field_simp
  ring

end VoltageDrop
