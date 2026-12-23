/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Dirichlet.Maximum

/-!
# The fundamental triangle

The triangle with vertices `0`, `d / 2` and the centre `b` of a cell is a fundamental domain for the
group of symmetries of each of the two lattices. See `blueprint/D_location.md`.

## Implementation notes

The file also contains the invariance of the domain and of the solution under the symmetries of the
lattices, the identities for the derivatives under the reflections, used in `Square` and `Triangle`,
and the two rotations of the centre, used in `Center`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d ε : ℝ} {α : ℂ} {u : ℂ → ℝ}

/-- The square lattice is the lattice of the first case of (4.3). -/
theorem squareLattice_eq_lattice : squareLattice = lattice ((1 : ℝ) : ℂ) I := by
  rw [ofReal_one, squareLattice]

/-- The closed triangle with vertices `0`, `d / 2` and the centre `b` of the cell. -/
def tile (q : ℕ) (d : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ Real.tan (π / q) * z.re ∧ z.re ≤ d / 2}

/-- The triangle of the square lattice. -/
theorem mem_tile_four {z : ℂ} : z ∈ tile 4 1 ↔ 0 ≤ z.im ∧ z.im ≤ z.re ∧ z.re ≤ 1 / 2 := by
  simp [tile, Real.tan_pi_div_four]

/-- The triangle of the triangular lattice. -/
theorem mem_tile_six {z : ℂ} :
    z ∈ tile 6 d ↔ 0 ≤ z.im ∧ z.im ≤ z.re / √3 ∧ z.re ≤ d / 2 := by
  have e : Real.tan (π / (6 : ℕ)) * z.re = z.re / √3 := by
    rw [Nat.cast_ofNat, Real.tan_pi_div_six, one_div_mul_eq_div]
  unfold tile
  rw [Set.mem_ofPred_eq, e]

/-- The slope of the triangle is positive. -/
theorem IsParam.tan_pos (h : IsParam q d α) : 0 < Real.tan (π / q) := by
  have hq : (4 : ℝ) ≤ q := by exact_mod_cast h.four_le
  refine Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos Real.pi_pos (by linarith)) ?_
  exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)

/-- The triangle is compact. -/
theorem IsParam.isCompact_tile (h : IsParam q d α) : IsCompact (tile q d) := by
  have ht := h.tan_pos
  have hc : IsClosed (tile q d) :=
    (isClosed_le continuous_const continuous_im).inter
      ((isClosed_le continuous_im (continuous_const.mul continuous_re)).inter
        (isClosed_le continuous_re continuous_const))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := d / 2)).reProdIm
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.tan (π / q) * (d / 2)))).of_isClosed_subset hc ?_
  rintro z ⟨h0, h1, h2⟩
  have hx : 0 ≤ z.re := nonneg_of_mul_nonneg_right (h0.trans h1) ht
  exact ⟨⟨hx, h2⟩, h0, h1.trans (mul_le_mul_of_nonneg_left h2 ht.le)⟩

/-- A linear function on a triangle with a vertex at `0` is bounded by its values at the
vertices. -/
private theorem two_mul_dot_le {a b t d x y N : ℝ} (hd : 0 < d) (ht : 0 < t) (hN : 0 ≤ N)
    (h1 : d * a ≤ N) (h2 : d * (a + t * b) ≤ N) (hy : 0 ≤ y) (hyx : y ≤ t * x)
    (hx : x ≤ d / 2) : 2 * (a * x + b * y) ≤ N := by
  have : t * d * (2 * (a * x + b * y)) = 2 * ((t * x - y) * (d * a) +
      y * (d * (a + t * b))) := by ring
  have h3 : (t * x - y) * (d * a) + y * (d * (a + t * b)) ≤ (t * x - y) * N + y * N :=
    add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hy)
  have h4 : t * x * N ≤ t * (d / 2) * N := by gcongr
  refine le_of_mul_le_mul_left (a := t * d) ?_ (mul_pos ht hd)
  linarith

/-- The points of the triangle are not farther from `0` than from another point of the lattice. -/
theorem IsParam.norm_le_norm_sub_of_mem_tile (h : IsParam q d α) {z l : ℂ}
    (hz : z ∈ tile q d) (hl : l ∈ lattice d α) : ‖z‖ ≤ ‖z - l‖ := by
  have : 2 * (l.re * z.re + l.im * z.im) ≤ normSq l := by
    obtain ⟨m, n, rfl⟩ := hl
    have hm := Int.le_self_sq m
    have hn := Int.le_self_sq n
    cases h with
    | square =>
      obtain ⟨h0, h1, h2⟩ := mem_tile_four.1 hz
      have hm' : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hm
      have hn' : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hn
      refine two_mul_dot_le (t := 1) (d := 1) one_pos one_pos (normSq_nonneg _) ?_ ?_ h0
        (by simpa using h1) h2
      all_goals simp [normSq_apply]; nlinarith
    | triangular =>
      obtain ⟨h0, h1, h2⟩ := mem_tile_six.1 hz
      have hd : 0 < triSide := IsParam.triangular.pos
      have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hmn := Int.le_self_sq (m + n)
      have A : ((2 * m + n : ℤ) : ℝ) ≤ ((2 * (m ^ 2 + m * n + n ^ 2) : ℤ) : ℝ) := by
        exact_mod_cast (show 2 * m + n ≤ 2 * (m ^ 2 + m * n + n ^ 2) by nlinarith)
      have B : ((m + n : ℤ) : ℝ) ≤ ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast (show m + n ≤ m ^ 2 + m * n + n ^ 2 by nlinarith)
      push_cast at A B
      set l : ℂ := m * triSide + n * (exp (π / 3 * I) * triSide) with hldef
      have hre : l.re = triSide * (m + n / 2) := by
        rw [hldef, exp_pi_div_three_mul_I]; simp; ring
      have him : l.im = triSide * (n * √3 / 2) := by
        rw [hldef, exp_pi_div_three_mul_I]; simp; ring
      have hN : normSq l = triSide ^ 2 * (m ^ 2 + m * n + n ^ 2) := by
        rw [normSq_apply, hre, him]
        linear_combination (triSide ^ 2 * (n : ℝ) ^ 2 / 4) * hs
      refine two_mul_dot_le (t := 1 / √3) (d := triSide) hd (by positivity) (normSq_nonneg _)
        ?_ ?_ h0 (by rwa [one_div_mul_eq_div]) h2
      · rw [hN, hre]
        have := mul_le_mul_of_nonneg_left A (sq_nonneg triSide)
        nlinarith
      · have e : l.re + 1 / √3 * l.im = triSide * (m + n) := by
          rw [hre, him]; field_simp; ring
        rw [hN, e]
        have := mul_le_mul_of_nonneg_left B (sq_nonneg triSide)
        nlinarith
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, sub_re, sub_im] at this ⊢
  linarith

/-- The points of the lattice different from `0` are at distance at least `d / 2` from the
triangle, so the only pad that meets the triangle is the one with centre `0`. -/
theorem IsParam.half_le_norm_sub_of_mem_tile (h : IsParam q d α) {z l : ℂ}
    (hz : z ∈ tile q d) (hl : l ∈ lattice d α) (h0 : l ≠ 0) : d / 2 ≤ ‖z - l‖ := by
  have h1 := h.le_norm hl h0
  have h2 : ‖l‖ ≤ ‖z‖ + ‖z - l‖ := by
    calc ‖l‖ = ‖z - (z - l)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have h3 := h.norm_le_norm_sub_of_mem_tile hz hl
  linarith

/-- Powers of `α` preserve the lattice. -/
private theorem pow_mul_mem (h : IsParam q d α) {l : ℂ} (hl : l ∈ lattice d α) (n : ℕ) :
    α ^ n * l ∈ lattice d α := by
  induction n with
  | zero => simpa using hl
  | succ n ih => rw [pow_succ', mul_assoc]; exact h.mul_mem_iff.2 ih

/-- There is a nearest point of the lattice. -/
private theorem exists_forall_norm_le (h : IsParam q d α) (z : ℂ) :
    ∃ l ∈ lattice d α, ∀ l' ∈ lattice d α, ‖z - l‖ ≤ ‖z - l - l'‖ := by
  obtain ⟨l₀, hl₀, hd⟩ := h.exists_norm_sub_le z
  have hmem : ∀ l ∈ lattice d α, ‖z - l‖ ≤ d → l ∈ lattice d α ∩ closedBall 0 (‖z‖ + d) := by
    refine fun l hl hle ↦ ⟨hl, mem_closedBall_zero_iff.2 ?_⟩
    calc ‖l‖ = ‖z - (z - l)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖z‖ + d := (norm_sub_le _ _).trans (by gcongr)
  obtain ⟨l, hl, hmin⟩ := Set.exists_min_image _ (fun l ↦ ‖z - l‖)
    (h.finite_inter_closedBall (‖z‖ + d)) ⟨l₀, hmem l₀ hl₀ hd⟩
  refine ⟨l, hl.1, fun l' hl' ↦ ?_⟩
  have hll : l + l' ∈ lattice d α := add_mem_lattice hl.1 hl'
  rw [sub_sub]
  rcases le_or_gt ‖z - (l + l')‖ d with hc | hc
  · exact hmin _ (hmem _ hll hc)
  · exact ((hmin _ (hmem l₀ hl₀ hd)).trans hd).trans hc.le

/-- A point which is not farther from `0` than from the other points of the lattice is moved into
the triangle by a rotation and possibly a conjugation. -/
private theorem exists_rotation_mem_tile (h : IsParam q d α) {w : ℂ}
    (hw : ∀ l ∈ lattice d α, ‖w‖ ≤ ‖w - l‖) :
    ∃ n : ℕ, α ^ n * w ∈ tile q d ∨ conj (α ^ n * w) ∈ tile q d := by
  have hq4 := h.four_le
  have hq : (4 : ℝ) ≤ q := by exact_mod_cast hq4
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  set k : ℤ := round (arg w * q / (2 * π)) with hk
  set θ : ℝ := arg w - 2 * π * k / q with hθ
  have hθle : |θ| ≤ π / q := by
    have h1 := abs_sub_round (arg w * q / (2 * π))
    rw [← hk] at h1
    have e : θ = (arg w * q / (2 * π) - k) * (2 * π / q) := by
      rw [hθ]; field_simp
    rw [e, abs_mul, abs_of_pos (show 0 < 2 * π / q by positivity)]
    calc _ ≤ 1 / 2 * (2 * π / q) := by gcongr
      _ = π / q := by ring
  set n : ℕ := ((-k) % (q : ℤ)).toNat with hn
  have hαq : α ^ (q : ℤ) = 1 := by rw [zpow_natCast]; exact h.isPrimitiveRoot.pow_eq_one
  have hα0 : α ≠ 0 := by
    intro h0
    simpa [h0] using h.norm_eq_one
  have hpow : α ^ n = α ^ (-k) := by
    have h1 : (n : ℤ) = (-k) % (q : ℤ) := by
      rw [hn, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    rw [← zpow_natCast α n, h1]
    conv_rhs => rw [← Int.emod_add_mul_ediv (-k) q]
    rw [zpow_add₀ hα0, zpow_mul, hαq, one_zpow, mul_one]
  have hrot : α ^ n * w = ‖w‖ * exp (θ * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
    rw [hpow, h.eq_exp, ← exp_intCast_mul, mul_left_comm, ← exp_add, hθ]
    congr 2
    push_cast; ring
  have hz' : ∀ l ∈ lattice d α, ‖α ^ n * w‖ ≤ ‖α ^ n * w - l‖ := by
    intro l hl
    have h1 := hw _ (pow_mul_mem h hl (n * (q - 1)))
    have e : α ^ n * α ^ (n * (q - 1)) = 1 := by
      rw [← pow_add, show n + n * (q - 1) = q * n by
        obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        subst hm; simp; ring, pow_mul, h.isPrimitiveRoot.pow_eq_one, one_pow]
    have e2 : α ^ n * w - l = α ^ n * (w - α ^ (n * (q - 1)) * l) := by
      rw [mul_sub, ← mul_assoc, e, one_mul]
    rw [e2, norm_mul, norm_mul, norm_pow, h.norm_eq_one, one_pow, one_mul, one_mul]
    exact h1
  have htile : ∀ v : ℂ, ∀ φ : ℝ, v = ‖w‖ * exp (φ * I) → 0 ≤ φ → φ ≤ π / q →
      (∀ l ∈ lattice d α, ‖v‖ ≤ ‖v - l‖) → v ∈ tile q d := by
    intro v φ hv h0 h1 hmin
    have hre : v.re = ‖w‖ * Real.cos φ := by rw [hv, re_ofReal_mul, exp_ofReal_mul_I_re]
    have him : v.im = ‖w‖ * Real.sin φ := by rw [hv, im_ofReal_mul, exp_ofReal_mul_I_im]
    have hπq : π / q < π / 2 := div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
    have hφ2 : φ < π / 2 := h1.trans_lt hπq
    have hφπ : φ ≤ π := by linarith [Real.pi_pos]
    have hcos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [him]; exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi h0 hφπ)
    · have htan : Real.tan φ ≤ Real.tan (π / q) :=
        Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], hφ2⟩
          ⟨by linarith [Real.pi_pos], hπq⟩ h1
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos] at htan
      rw [hre, him, mul_left_comm]
      exact mul_le_mul_of_nonneg_left htan (norm_nonneg _)
    · have hdmem : (d : ℂ) ∈ lattice d α := ⟨1, 0, by simp⟩
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hmin _ hdmem) 2
      rw [Complex.sq_norm, Complex.sq_norm] at h2
      simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at h2
      have hd := h.pos
      nlinarith
  refine ⟨n, ?_⟩
  rcases le_total 0 θ with h0 | h0
  · exact Or.inl (htile _ θ hrot h0 ((le_abs_self _).trans hθle) hz')
  · refine Or.inr (htile _ (-θ) ?_ (by linarith) ((neg_le_abs _).trans hθle) fun l hl ↦ ?_)
    · rw [hrot, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
      congr 2
      push_cast; ring
    · have h1 := hz' _ (h.conj_mem_iff.2 hl)
      rw [RCLike.norm_conj, ← RCLike.norm_conj (conj (α ^ n * w) - l), map_sub,
        Complex.conj_conj]
      exact h1

/-- The rotation of the centre of a square by a quarter of a turn is equivalent to it. -/
theorem I_mul_center_sub_mem : I * center 4 1 - center 4 1 ∈ lattice ((1 : ℝ) : ℂ) I := by
  refine ⟨-1, 0, ?_⟩
  rw [center_four]
  push_cast
  linear_combination (1 / 2 : ℂ) * I_sq

/-- The rotation of the centre of a triangle by a sixth of a turn is equivalent to its
opposite. -/
theorem exp_mul_center_add_mem :
    exp (π / 3 * I) * center 6 triSide + center 6 triSide ∈
      lattice (triSide : ℂ) (exp (π / 3 * I)) := by
  refine ⟨0, 1, ?_⟩
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hc : center 6 triSide = triSide / 2 * (1 + √3 / 3 * I) := by
    have e : (1 / √3 : ℝ) = √3 / 3 := by
      rw [Real.sqrt_div_self', one_div]
    rw [center, Nat.cast_ofNat, Real.tan_pi_div_six, e]
    push_cast; ring
  rw [exp_pi_div_three_mul_I, hc]
  push_cast
  linear_combination ((triSide : ℂ) / 12 * I ^ 2) * hs + ((triSide : ℂ) / 4) * I_sq

/-- The images of the centre under the rotations are `±b` modulo the lattice. -/
private theorem pow_mul_center (h : IsParam q d α) (n : ℕ) :
    α ^ n * center q d - center q d ∈ lattice d α ∨
      α ^ n * center q d + center q d ∈ lattice d α := by
  have base : α * center q d - center q d ∈ lattice d α ∨
      α * center q d + center q d ∈ lattice d α := by
    cases h with
    | square => exact Or.inl I_mul_center_sub_mem
    | triangular => exact Or.inr exp_mul_center_add_mem
  induction n with
  | zero => simp [zero_mem_lattice]
  | succ n ih =>
    have e : α ^ (n + 1) * center q d = α * (α ^ n * center q d) := by ring
    rw [e]
    set c := center q d
    set x := α ^ n * c
    rcases ih with ih | ih <;> rcases base with b | b <;>
      have ih' := h.mul_mem_iff.2 ih
    · left
      convert add_mem_lattice ih' b using 1; ring
    · right
      convert add_mem_lattice ih' b using 1; ring
    · right
      convert add_mem_lattice ih' (neg_mem_lattice_iff.2 b) using 1; ring
    · left
      convert add_mem_lattice ih' (neg_mem_lattice_iff.2 b) using 1; ring

/-- Every point `z` of the plane is equivalent to a point `z'` of the triangle under the group of
symmetries of the lattice. The equivalence is expressed by the condition that every invariant
function has the same value at `z` and `z'`. -/
theorem IsParam.exists_mem_tile (h : IsParam q d α) (z : ℂ) :
    ∃ z' ∈ tile q d, (∀ {β : Type} (f : ℂ → β), (∀ w, ∀ l ∈ lattice d α, f (w + l) = f w) →
      (∀ w, f (α * w) = f w) → (∀ w, f (conj w) = f w) → f z' = f z) ∧
      (z' = center q d →
        z - center q d ∈ lattice d α ∨ z + center q d ∈ lattice d α) := by
  obtain ⟨l, hl, hmin⟩ := exists_forall_norm_le h z
  set w := z - l with hwdef
  obtain ⟨n, hn⟩ := exists_rotation_mem_tile h hmin
  have hpow : ∀ {β : Type} (f : ℂ → β), (∀ w, f (α * w) = f w) → ∀ (m : ℕ) (v : ℂ),
      f (α ^ m * v) = f v := by
    intro β f hf m v
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, hf, ih]
  have hfw : ∀ {β : Type} (f : ℂ → β), (∀ w, ∀ l ∈ lattice d α, f (w + l) = f w) → f w = f z := by
    intro β f hf
    rw [← hf w l hl, hwdef, sub_add_cancel]
  have hfin : ∀ m : ℕ, ∀ j : ℕ, α ^ m * w = α ^ j * center q d →
      z - center q d ∈ lattice d α ∨ z + center q d ∈ lattice d α := by
    intro m j hmj
    have hq4 := h.four_le
    have e : w = α ^ (m * (q - 1) + j) * center q d := by
      have h1 : α ^ (m * (q - 1)) * α ^ m = 1 := by
        rw [← pow_add, show m * (q - 1) + m = q * m by
          obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
          subst hk; simp; ring, pow_mul, h.isPrimitiveRoot.pow_eq_one, one_pow]
      rw [pow_add, mul_assoc, ← hmj, ← mul_assoc, h1, one_mul]
    have ez : z = w + l := by rw [hwdef, sub_add_cancel]
    rcases pow_mul_center h (m * (q - 1) + j) with hc | hc <;> rw [← e] at hc
    · left
      rw [ez, add_sub_right_comm]
      exact add_mem_lattice hc hl
    · right
      rw [ez, add_right_comm]
      exact add_mem_lattice hc hl
  rcases hn with hn | hn
  · refine ⟨_, hn, fun f hper hrot _ ↦ ?_, fun hc ↦ hfin n 0 (by simpa using hc)⟩
    rw [hpow f hrot, hfw f hper]
  · refine ⟨_, hn, fun f hper hrot hconj ↦ ?_, fun hc ↦ ?_⟩
    · rw [hconj, hpow f hrot, hfw f hper]
    · have hq4 := h.four_le
      have e1 : α ^ n * w = conj (center q d) := by rw [← hc, Complex.conj_conj]
      have e2 : α ^ (q - 1) * α = 1 := by
        rw [← pow_succ, show q - 1 + 1 = q by omega, h.isPrimitiveRoot.pow_eq_one]
      refine hfin n (q - 1) ?_
      rw [e1]
      conv_rhs => rw [← h.mul_conj_center]
      rw [← mul_assoc, e2, one_mul]

/-- The pads of the two lattices are disjoint for `ε < d / 2`. -/
theorem IsParam.two_mul_lt_norm_sub (h : IsParam q d α) (hεd : ε < d / 2) :
    ∀ a ∈ lattice d α, ∀ b ∈ lattice d α, a ≠ b → 2 * ε < ‖a - b‖ := by
  intro a ha b hb hab
  have hmem : a - b ∈ lattice d α := by
    rw [sub_eq_add_neg]
    exact add_mem_lattice ha (neg_mem_lattice_iff.2 hb)
  have := h.le_norm hmem (sub_ne_zero.2 hab)
  linarith

/-- Translations by points of the lattice preserve the domain. -/
theorem add_mem_region_lattice_iff {w l : ℂ} (hl : l ∈ lattice d α) :
    w + l ∈ region (lattice d α) ε ↔ w ∈ region (lattice d α) ε :=
  mem_region_isometry_iff (LinearIsometryEquiv.refl ℝ ℂ) l fun _ ↦ add_mem_lattice_iff hl

/-- Multiplication by `α` preserves the domain. -/
theorem IsParam.mul_mem_region_iff (h : IsParam q d α) {w : ℂ} :
    α * w ∈ region (lattice d α) ε ↔ w ∈ region (lattice d α) ε := by
  obtain ⟨a, rfl⟩ : ∃ a : Circle, (a : ℂ) = α :=
    ⟨⟨α, mem_sphere_zero_iff_norm.2 h.norm_eq_one⟩, rfl⟩
  have := mem_region_isometry_iff (P := lattice d a) (ε := ε) (rotation a) 0 (z := w)
    fun x ↦ by rw [add_zero, rotation_apply]; exact h.mul_mem_iff
  rwa [add_zero, rotation_apply] at this

/-- Conjugation preserves the domain. -/
theorem IsParam.conj_mem_region_iff (h : IsParam q d α) {w : ℂ} :
    conj w ∈ region (lattice d α) ε ↔ w ∈ region (lattice d α) ε := by
  have := mem_region_isometry_iff (P := lattice d α) (ε := ε) conjLIE 0 (z := w)
    fun x ↦ by rw [add_zero, conjLIE_apply]; exact h.conj_mem_iff
  rwa [add_zero, conjLIE_apply] at this

/-- The solution is periodic. -/
theorem IsVoltage.add_lattice (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u) (hε : 0 < ε)
    {z l : ℂ} (hz : z ∈ region (lattice d α) ε) (hl : l ∈ lattice d α) :
    u (z + l) = u z := by
  simpa using hu.apply_isometry h.locFinite ⟨0, zero_mem_lattice⟩ hε
    (LinearIsometryEquiv.refl ℝ ℂ) l (fun w ↦ add_mem_lattice_iff hl) (subset_closure hz)

/-- The solution is invariant under multiplication by `α`. -/
theorem IsVoltage.mul_param (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u) (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ region (lattice d α) ε) : u (α * z) = u z := by
  obtain ⟨a, ha⟩ : ∃ a : Circle, (a : ℂ) = α :=
    ⟨⟨α, mem_sphere_zero_iff_norm.2 h.norm_eq_one⟩, rfl⟩
  subst ha
  have := hu.apply_isometry h.locFinite ⟨0, zero_mem_lattice⟩ hε (rotation a) 0
    (fun w ↦ by rw [add_zero, rotation_apply]; exact h.mul_mem_iff) (subset_closure hz)
  rwa [add_zero, rotation_apply] at this

/-- The solution is invariant under conjugation. -/
theorem IsVoltage.conj_param (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u) (hε : 0 < ε)
    {z : ℂ} (hz : z ∈ region (lattice d α) ε) : u (conj z) = u z := by
  have := hu.apply_isometry h.locFinite ⟨0, zero_mem_lattice⟩ hε conjLIE 0
    (fun w ↦ by rw [add_zero, conjLIE_apply]; exact h.conj_mem_iff) (subset_closure hz)
  rwa [add_zero, conjLIE_apply] at this

/-! ## The symmetries of the derivatives -/

/-- The reflection `z ↦ -conj z + c`, `c` in the lattice, preserves the domain. -/
theorem IsParam.neg_conj_add_mem_region (h : IsParam q d α) {c z : ℂ} (hc : c ∈ lattice d α)
    (hz : z ∈ region (lattice d α) ε) : -conj z + c ∈ region (lattice d α) ε :=
  (mem_region_isometry_iff (conjLIE.trans (LinearIsometryEquiv.neg ℝ)) c (fun w ↦ by
    change -conj w + c ∈ lattice d α ↔ w ∈ lattice d α
    rw [add_mem_lattice_iff hc, neg_mem_lattice_iff, h.conj_mem_iff])).2 hz

/-- The derivative of the solution under the reflection `z ↦ -conj z + c`. -/
theorem IsVoltage.fderiv_neg_conj_add (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) {c z : ℂ} (hc : c ∈ lattice d α) (hz : z ∈ region (lattice d α) ε) (v : ℂ) :
    fderiv ℝ u (-conj z + c) (-conj v) = fderiv ℝ u z v :=
  hu.fderiv_isometry h.locFinite ⟨0, zero_mem_lattice⟩ hε
    (conjLIE.trans (LinearIsometryEquiv.neg ℝ)) c (fun w ↦ by
      change -conj w + c ∈ lattice d α ↔ w ∈ lattice d α
      rw [add_mem_lattice_iff hc, neg_mem_lattice_iff, h.conj_mem_iff]) hz v

/-- The derivative of the solution under conjugation. -/
theorem IsVoltage.fderiv_conj (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) {z : ℂ} (hz : z ∈ region (lattice d α) ε) (v : ℂ) :
    fderiv ℝ u (conj z) (conj v) = fderiv ℝ u z v := by
  have := hu.fderiv_isometry h.locFinite ⟨0, zero_mem_lattice⟩ hε conjLIE 0
    (fun w ↦ by rw [add_zero, conjLIE_apply]; exact h.conj_mem_iff) hz v
  rwa [add_zero, conjLIE_apply, conjLIE_apply] at this

/-- The derivative of the solution under the reflection `z ↦ α conj z` in the line `ℝ b`. -/
theorem IsVoltage.fderiv_mul_conj (h : IsParam q d α) (hu : IsVoltage (lattice d α) ε u)
    (hε : 0 < ε) {z : ℂ} (hz : z ∈ region (lattice d α) ε) (v : ℂ) :
    fderiv ℝ u (α * conj z) (α * conj v) = fderiv ℝ u z v := by
  obtain ⟨a, ha⟩ : ∃ a : Circle, (a : ℂ) = α :=
    ⟨⟨α, mem_sphere_zero_iff_norm.2 h.norm_eq_one⟩, rfl⟩
  have e : ∀ w, conjLIE.trans (rotation a) w = α * conj w := fun w ↦ by
    simp [rotation_apply, ha]
  have := hu.fderiv_isometry h.locFinite ⟨0, zero_mem_lattice⟩ hε (conjLIE.trans (rotation a)) 0
    (fun w ↦ by rw [add_zero, e, h.mul_mem_iff, h.conj_mem_iff]) hz v
  rwa [add_zero, e, e] at this

end VoltageDrop
