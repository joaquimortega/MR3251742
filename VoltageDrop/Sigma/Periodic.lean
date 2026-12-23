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

## Implementation notes

(4.11) and (4.12) are both read off the private lemma `IsParam.zeta_eq_sum`, the expansion of `ζ`
at an arbitrary point, symmetrised under `λ ↦ α^k λ`. The hypothesis `h` of
`IsParam.potential_neg` is not used (`σ` is odd for every `d` and `α`); it only provides the dot
notation.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {q : ℕ} {d : ℝ} {α : ℂ}

private theorem IsParam.ne_zero (h : IsParam q d α) : α ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)

/-- Multiplication by `α ^ k` permutes the nonzero points of the lattice. -/
private def IsParam.rot (h : IsParam q d α) (k : ℕ) :
    ↥(lattice d α \ {0}) ≃ ↥(lattice d α \ {0}) :=
  (Equiv.mulLeft₀ (α ^ k) (pow_ne_zero k h.ne_zero)).subtypeEquiv fun w ↦ by
    have hmem : ∀ n : ℕ, α ^ n * w ∈ lattice d α ↔ w ∈ lattice d α := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, h.mul_mem_iff, ih]
    exact and_congr (hmem k).symm (by simp [h.ne_zero])

/-- The partial fraction expansion of `ζ`, symmetrised under the rotations of the lattice. -/
private theorem IsParam.zeta_eq_sum (h : IsParam q d α) (w : ℂ) :
    zeta (lattice d α) w = 1 / w +
      1 / q * ∑' l : ↥(lattice d α \ {0}), ∑ k ∈ Finset.range q, 1 / (w - α ^ k * l) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  set f : ℂ → ℂ := fun l ↦ 1 / (w - l) + 1 / l + w / l ^ 2 with hf
  have hs : Summable fun l : ↥(lattice d α \ {0}) ↦ f l := by
    obtain ⟨L, hL⟩ : ∃ L : PeriodPair, (L.lattice : Set ℂ) = lattice d α :=
      ⟨_, coe_lattice_pair hd h.im_pos⟩
    rw [← hL]
    exact (L.hasSum_weierstrassZeta w).summable.comp_injective
      (i := Set.inclusion Set.sdiff_subset) (Set.inclusion_injective _)
  have hsk : ∀ k, Summable fun l : ↥(lattice d α \ {0}) ↦ f (α ^ k * l) := fun k ↦
    (h.rot k).summable_iff.2 hs
  have hk : ∀ k, ∑' l : ↥(lattice d α \ {0}), f (α ^ k * l) =
      ∑' l : ↥(lattice d α \ {0}), f l := fun k ↦ (h.rot k).tsum_eq fun l ↦ f l
  have hsum : ∀ l : ℂ, ∑ k ∈ Finset.range q, f (α ^ k * l) =
      ∑ k ∈ Finset.range q, 1 / (w - α ^ k * l) := by
    intro l
    have h1 : ∑ k ∈ Finset.range q, 1 / (α ^ k * l) = 0 := by
      simp_rw [one_div, mul_inv, ← Finset.sum_mul, h.sum_inv_pow, zero_mul]
    have h2 : ∑ k ∈ Finset.range q, w / (α ^ k * l) ^ 2 = 0 := by
      simp_rw [div_eq_mul_inv, mul_pow, mul_inv, ← pow_mul, mul_comm _ 2, ← Finset.mul_sum,
        ← Finset.sum_mul, h.sum_inv_pow_two_mul, zero_mul, mul_zero]
    simp only [hf, Finset.sum_add_distrib, h1, h2, add_zero]
  have hq : (q : ℂ) ≠ 0 := by
    have := h.four_le
    exact_mod_cast (show q ≠ 0 by omega)
  have key : ∑' l : ↥(lattice d α \ {0}), ∑ k ∈ Finset.range q, 1 / (w - α ^ k * l) =
      q * ∑' l : ↥(lattice d α \ {0}), f l := by
    rw [tsum_congr fun l : ↥(lattice d α \ {0}) ↦ (hsum l).symm,
      Summable.tsum_finsetSum fun k _ ↦ hsk k]
    simp [hk]
  rw [key, ← mul_assoc, one_div_mul_cancel hq, one_mul, zeta]

/-- **Identity (4.11)**: `η₁ = 2 / d + S`. -/
theorem IsParam.zeta_first (h : IsParam q d α) :
    zeta (lattice d α) (d / 2) = 2 / d +
      1 / q * ∑' l : ↥(lattice d α \ {0}), ∑ k ∈ Finset.range q, 1 / (d / 2 - α ^ k * l) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [h.zeta_eq_sum]
  congr 1
  field_simp

/-- **Identity (4.12)**: `η₃ = (2 / d + S) / α`. -/
theorem IsParam.zeta_second (h : IsParam q d α) :
    zeta (lattice d α) (α * d / 2) = (2 / d +
      1 / q * ∑' l : ↥(lattice d α \ {0}), ∑ k ∈ Finset.range q, 1 / (d / 2 - α ^ k * l)) *
        (1 / α) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hα := h.ne_zero
  have hshift : ∀ l : ℂ, ∑ k ∈ Finset.range q, 1 / (α * d / 2 - α ^ k * l) =
      α⁻¹ * ∑ k ∈ Finset.range q, 1 / (d / 2 - α ^ k * l) := by
    intro l
    set g : ℕ → ℂ := fun k ↦ 1 / (d / 2 - α ^ k * l) with hg
    have hper : ∑ k ∈ Finset.range q, g k = ∑ k ∈ Finset.range q, 1 / (d / 2 - α ^ k * (α⁻¹ * l))
        := by
      have hq : α ^ q = 1 := h.isPrimitiveRoot.pow_eq_one
      have h1 := (Finset.sum_range_succ' (fun k ↦ 1 / (d / 2 - α ^ k * (α⁻¹ * l))) q).symm.trans
        (Finset.sum_range_succ (fun k ↦ 1 / (d / 2 - α ^ k * (α⁻¹ * l))) q)
      rw [hq, pow_zero] at h1
      rw [← add_right_cancel h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hg, pow_succ, mul_assoc, mul_inv_cancel_left₀ hα]
    rw [hper, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_div, one_div, ← mul_inv]
    congr 1
    field_simp
  rw [h.zeta_eq_sum, tsum_congr fun l : ↥(lattice d α \ {0}) ↦ hshift l, tsum_mul_left]
  field_simp

/-- **Identity (4.14)** for `η₁`, after the simplification `α² - 1 = 2 i (Im α) α` and
`d² Im α = 1`. -/
theorem IsParam.zeta_first_eq (h : IsParam q d α) :
    zeta (lattice d α) (d / 2) = π * d / 2 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hα := h.ne_zero
  have h13 : zeta (lattice d α) (α * d / 2) = zeta (lattice d α) (d / 2) * (1 / α) := by
    rw [h.zeta_second, h.zeta_first]
  have hL := legendre hd h.im_pos
  rw [h13] at hL
  have harea : (d : ℂ) ^ 2 * α.im = 1 := by exact_mod_cast h.sq_mul_im
  have hsq := h.sq_sub_one
  generalize zeta (lattice d α) (d / 2) = η at hL ⊢
  have h1 : d * η * (α ^ 2 - 1) = I * π * α := by
    field_simp at hL
    linear_combination hL
  rw [hsq] at h1
  have h2 : 2 * d * η * α.im = π :=
    mul_right_cancel₀ (mul_ne_zero I_ne_zero hα) (by linear_combination h1)
  linear_combination (d / 2 : ℂ) * h2 - η * harea

/-- **Identity (4.14)** for `η₃`. -/
theorem IsParam.zeta_second_eq (h : IsParam q d α) :
    zeta (lattice d α) (α * d / 2) = π * d / 2 * conj α := by
  have h13 : zeta (lattice d α) (α * d / 2) = zeta (lattice d α) (d / 2) * (1 / α) := by
    rw [h.zeta_second, h.zeta_first]
  rw [h13, h.zeta_first_eq, one_div, inv_eq_conj h.norm_eq_one]

/-- **The quasi-periodicity (4.17).** -/
theorem IsParam.sigma_add (h : IsParam q d α) (z : ℂ) (m n : ℤ) :
    sigma (lattice d α) (z + (m * d + n * (α * d))) =
      (-1) ^ (m + n + m * n) *
        exp (π * conj (m * d + n * (α * d)) * z + π / 2 * ‖(m * d + n * (α * d) : ℂ)‖ ^ 2) *
        sigma (lattice d α) z := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [sigma_add_lattice hd h.im_pos, h.zeta_first_eq, h.zeta_second_eq]
  congr 3
  rw [← mul_conj']
  simp only [map_add, map_mul, map_intCast, conj_ofReal]
  ring

/-- The modulus of (4.17). -/
theorem IsParam.norm_sigma_add (h : IsParam q d α) (z : ℂ) {l : ℂ} (hl : l ∈ lattice d α) :
    ‖sigma (lattice d α) (z + l)‖ =
      Real.exp (π / 2 * (‖z + l‖ ^ 2 - ‖z‖ ^ 2)) * ‖sigma (lattice d α) z‖ := by
  obtain ⟨m, n, rfl⟩ := hl
  rw [h.sigma_add, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_exp]
  congr 2
  generalize (m : ℂ) * d + n * (α * d) = l
  rw [Complex.sq_norm, Complex.sq_norm, normSq_add,
    show (π : ℂ) / 2 * (‖l‖ : ℂ) ^ 2 = ((π / 2 * normSq l : ℝ) : ℂ) by
      rw [← Complex.sq_norm]; push_cast; ring,
    add_re, ofReal_re, mul_assoc, re_ofReal_mul,
    show (conj l * z).re = (z * conj l).re by rw [mul_comm]]
  ring

/-- Multiplication by `α`. -/
theorem IsParam.sigma_mul (h : IsParam q d α) (z : ℂ) :
    sigma (lattice d α) (α * z) = α * sigma (lattice d α) z := by
  have hα := h.ne_zero
  have e : lattice (α * d) α = lattice d α := by
    ext w
    have h1 := mul_mem_lattice_mul_iff (d := (d : ℂ)) (α := α) (z := α⁻¹ * w) hα
    have h2 := h.mul_mem_iff (z := α⁻¹ * w)
    rw [mul_inv_cancel_left₀ hα] at h1 h2
    exact h1.trans h2.symm
  have := sigma_mul_lattice (d := (d : ℂ)) (α := α) hα z
  rwa [e] at this

/-- Conjugation. -/
theorem IsParam.sigma_conj (h : IsParam q d α) (z : ℂ) :
    sigma (lattice d α) (conj z) = conj (sigma (lattice d α) z) := by
  have hcl : ∀ w ∈ lattice d α \ {0}, conj w ∈ lattice d α \ {0} := fun w hw ↦
    ⟨h.conj_mem_iff.2 hw.1, (map_ne_zero _).2 hw.2⟩
  let e : ↥(lattice d α \ {0}) ≃ ↥(lattice d α \ {0}) :=
    { toFun := fun l ↦ ⟨conj l.val, hcl _ l.property⟩
      invFun := fun l ↦ ⟨conj l.val, hcl _ l.property⟩
      left_inv := fun l ↦ Subtype.ext (conj_conj _)
      right_inv := fun l ↦ Subtype.ext (conj_conj _) }
  rw [sigma, sigma, map_mul]
  congr 1
  rw [Function.LeftInverse.map_tprod _ (g := starRingEnd ℂ) continuous_conj
    (g' := starRingEnd ℂ) continuous_conj conj_conj, ← e.tprod_eq]
  refine tprod_congr fun l ↦ ?_
  change (1 - conj z / conj (l : ℂ)) *
    exp (conj z / conj (l : ℂ) + conj z ^ 2 / (2 * conj (l : ℂ) ^ 2)) = _
  simp only [map_mul, map_sub, map_one, ← exp_conj, map_add, map_div₀, map_pow, map_ofNat]

/-- **Identity (4.20).** -/
theorem IsParam.sigma_pow_mul_conj (h : IsParam q d α) (k : ℕ) (z : ℂ) :
    sigma (lattice d α) (α ^ (2 * k) * conj z) =
      α ^ (2 * k) * conj (sigma (lattice d α) z) := by
  have hpow : ∀ (n : ℕ) (w : ℂ),
      sigma (lattice d α) (α ^ n * w) = α ^ n * sigma (lattice d α) w := by
    intro n w
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, h.sigma_mul, ih, mul_assoc]
  rw [hpow, h.sigma_conj]

/-! ## The function `h` -/

/-- **Lemma 2**: `h` is periodic. -/
theorem IsParam.potential_add (h : IsParam q d α) {z l : ℂ} (hz : z ∉ lattice d α)
    (hl : l ∈ lattice d α) : potential (lattice d α) (z + l) = potential (lattice d α) z := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have h0 : ‖sigma (lattice d α) z‖ ≠ 0 :=
    norm_ne_zero_iff.2 fun h0 ↦ hz ((sigma_eq_zero_iff hd h.im_pos).1 h0)
  rw [potential, potential, h.norm_sigma_add z hl, Real.log_mul (Real.exp_pos _).ne' h0,
    Real.log_exp]
  field_simp
  ring

/-- **Lemma 2**, identity (4.19): `h` is invariant under the reflections in the sides. -/
theorem IsParam.potential_pow_mul_conj (h : IsParam q d α) (k : ℕ) (z : ℂ) :
    potential (lattice d α) (α ^ (2 * k) * conj z) = potential (lattice d α) z := by
  rw [potential, potential, h.sigma_pow_mul_conj, norm_mul, norm_mul, norm_pow,
    h.norm_eq_one, one_pow, one_mul, one_mul, RCLike.norm_conj, RCLike.norm_conj]

/-- `h` is invariant under multiplication by `α`. -/
theorem IsParam.potential_mul (h : IsParam q d α) (z : ℂ) :
    potential (lattice d α) (α * z) = potential (lattice d α) z := by
  rw [potential, potential, h.sigma_mul, norm_mul, norm_mul, h.norm_eq_one, one_mul, one_mul]

/-- `h` is invariant under conjugation. -/
theorem IsParam.potential_conj (h : IsParam q d α) (z : ℂ) :
    potential (lattice d α) (conj z) = potential (lattice d α) z := by
  rw [potential, potential, h.sigma_conj, RCLike.norm_conj, RCLike.norm_conj]

/-- `h` is even. -/
theorem IsParam.potential_neg (h : IsParam q d α) (z : ℂ) :
    potential (lattice d α) (-z) = potential (lattice d α) z := by
  rw [potential, potential, sigma_neg, norm_neg, norm_neg]

private theorem IsParam.harmonicAt_log_norm_sigma (h : IsParam q d α) {z : ℂ}
    (hz : z ∉ lattice d α) :
    InnerProductSpace.HarmonicAt (fun w ↦ Real.log ‖sigma (lattice d α) w‖) z := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  exact ((differentiable_sigma hd h.im_pos).analyticAt z).harmonicAt_log_norm
    fun h0 ↦ hz ((sigma_eq_zero_iff hd h.im_pos).1 h0)

/-- `Δ |z|² = 4`. -/
private theorem laplacian_norm_sq (z : ℂ) : Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
  have h1 : fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) = ⇑(2 • innerSL ℝ (E := ℂ)) :=
    fderiv_norm_sq (F := ℂ)
  have h2 : ∀ v : ℂ, iteratedFDeriv ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z ![v, v] = 2 * ‖v‖ ^ 2 := by
    intro v
    rw [iteratedFDeriv_two_apply, h1, ContinuousLinearMap.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    exact congrArg (2 * ·) (real_inner_self_eq_norm_sq v)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 _ z ![1, 1] + iteratedFDeriv ℝ 2 _ z ![I, I] = _
  rw [h2, h2, norm_one, norm_I]
  norm_num

/-- `h` is smooth outside the lattice. -/
theorem IsParam.contDiffAt_potential (h : IsParam q d α) {z : ℂ} (hz : z ∉ lattice d α) :
    ContDiffAt ℝ 2 (potential (lattice d α)) z := by
  have h1 := (h.harmonicAt_log_norm_sigma hz).1
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  exact (contDiffAt_const.mul h1).add (h2.div_const 4)

/-- `Δh = 1` outside the lattice. -/
theorem IsParam.laplacian_potential (h : IsParam q d α) {z : ℂ} (hz : z ∉ lattice d α) :
    Δ (potential (lattice d α)) z = 1 := by
  have h1 := h.harmonicAt_log_norm_sigma hz
  have h2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have e : potential (lattice d α) =
      (-(1 / (2 * π)) : ℝ) • (fun w ↦ Real.log ‖sigma (lattice d α) w‖) +
        (1 / 4 : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2 := by
    funext w
    simp only [potential, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 : ContDiffAt ℝ 2 ((-(1 / (2 * π)) : ℝ) • fun w ↦ Real.log ‖sigma (lattice d α) w‖) z :=
    by
    rw [Pi.smul_def]
    exact h1.1.const_smul _
  have h4 : ContDiffAt ℝ 2 ((1 / 4 : ℝ) • fun w : ℂ ↦ ‖w‖ ^ 2) z := by
    rw [Pi.smul_def]
    exact h2.const_smul _
  rw [e, h3.laplacian_add h4, InnerProductSpace.laplacian_smul _ h1.1,
    InnerProductSpace.laplacian_smul _ h2, h1.2.self_of_nhds,
    laplacian_norm_sq]
  norm_num

/-- `h` is bounded at a positive distance from the lattice. -/
theorem IsParam.exists_abs_potential_le (h : IsParam q d α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ z : ℂ, (∀ l ∈ lattice d α, ε ≤ ‖z - l‖) →
      |potential (lattice d α) z| ≤ C := by
  set K : Set ℂ := closedBall 0 d ∩ {z | ∀ l ∈ lattice d α, ε ≤ ‖z - l‖}
  have hnot : ∀ z : ℂ, (∀ l ∈ lattice d α, ε ≤ ‖z - l‖) → z ∉ lattice d α := by
    intro z hz hmem
    have := hz z hmem
    rw [sub_self, norm_zero] at this
    linarith
  have hKc : IsCompact K := by
    refine (isCompact_closedBall 0 (d : ℝ)).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun l _ ↦ isClosed_le continuous_const (by fun_prop)
  have hcont : ContinuousOn (potential (lattice d α)) K := fun z hz ↦
    (h.contDiffAt_potential (hnot z hz.2)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun z hz ↦ ?_⟩
  obtain ⟨l, hl, hzl⟩ := h.exists_norm_sub_le z
  have hw : ∀ l' ∈ lattice d α, ε ≤ ‖z - l - l'‖ := fun l' hl' ↦ by
    rw [sub_sub]
    exact hz _ (add_mem_lattice hl hl')
  have := h.potential_add (hnot _ hw) hl
  rw [sub_add_cancel] at this
  rw [this, ← Real.norm_eq_abs]
  exact hC _ ⟨mem_closedBall_zero_iff.2 hzl, hw⟩

end VoltageDrop
