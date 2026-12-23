/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Lattice.Pair

/-!
# Quasi-periodicity of the `σ`-function

Section 4.2 of the paper, for a general lattice `lattice d α`, that is `2w₁ = d`, `2w₃ = α d` with
`Im (w₃ / w₁) > 0`. See `blueprint/B_sigma.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {d α : ℂ}

/-- The `σ`-function is entire. -/
theorem differentiable_sigma (hd : d ≠ 0) (hα : 0 < α.im) :
    Differentiable ℂ (sigma (lattice d α)) := by
  rw [← coe_lattice_pair hd hα, funext (sigma_coe_lattice _)]
  exact (pair d α hd hα).differentiable_weierstrassSigma

/-- The zeros of the `σ`-function are the points of the lattice. -/
theorem sigma_eq_zero_iff (hd : d ≠ 0) (hα : 0 < α.im) {z : ℂ} :
    sigma (lattice d α) z = 0 ↔ z ∈ lattice d α := by
  rw [← coe_lattice_pair hd hα, sigma_coe_lattice]
  exact (pair d α hd hα).weierstrassSigma_eq_zero_iff

/-- The `σ`-function is odd. -/
theorem sigma_neg (d α z : ℂ) :
    sigma (lattice d α) (-z) = -sigma (lattice d α) z := by
  have hneg : ∀ w ∈ lattice d α \ {0}, -w ∈ lattice d α \ {0} := fun w hw ↦
    ⟨neg_mem_lattice_iff.2 hw.1, neg_ne_zero.2 hw.2⟩
  let e : ↥(lattice d α \ {0}) ≃ ↥(lattice d α \ {0}) :=
    { toFun := fun l ↦ ⟨-l.val, hneg _ l.property⟩
      invFun := fun l ↦ ⟨-l.val, hneg _ l.property⟩
      left_inv := fun l ↦ Subtype.ext (neg_neg _)
      right_inv := fun l ↦ Subtype.ext (neg_neg _) }
  have h : ∏' l : ↥(lattice d α \ {0}), (1 - -z / l) * exp (-z / l + (-z) ^ 2 / (2 * l ^ 2)) =
      ∏' l : ↥(lattice d α \ {0}), (1 - z / l) * exp (z / l + z ^ 2 / (2 * l ^ 2)) := by
    refine (e.tprod_eq fun l : ↥(lattice d α \ {0}) ↦
      (1 - -z / (l : ℂ)) * exp (-z / l + (-z) ^ 2 / (2 * (l : ℂ) ^ 2))).symm.trans
      (tprod_congr fun l ↦ ?_)
    change (1 - -z / -(l : ℂ)) * exp (-z / -(l : ℂ) + (-z) ^ 2 / (2 * (-(l : ℂ)) ^ 2)) = _
    rw [neg_div_neg_eq, neg_sq, neg_sq]
  rw [sigma, h, sigma, neg_mul]

/-- `σ(z) = z s(z)` with `s` entire and `s(0) = 1`. -/
theorem exists_sigma_eq_mul (hd : d ≠ 0) (hα : 0 < α.im) :
    ∃ s : ℂ → ℂ, Differentiable ℂ s ∧ s 0 = 1 ∧ ∀ z, sigma (lattice d α) z = z * s z := by
  have hσ := differentiable_sigma hd hα
  refine ⟨dslope (sigma (lattice d α)) 0, ?_, ?_, fun z ↦ ?_⟩
  · exact differentiableOn_univ.1
      ((Complex.differentiableOn_dslope Filter.univ_mem).2 hσ.differentiableOn)
  · rw [dslope_same, ← coe_lattice_pair hd hα, funext (sigma_coe_lattice _),
      (pair d α hd hα).deriv_weierstrassSigma_zero]
  · have h0 : sigma (lattice d α) 0 = 0 := (sigma_eq_zero_iff hd hα).2 zero_mem_lattice
    have := sub_smul_dslope (sigma (lattice d α)) 0 z
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm

/-- The `σ`-function scales linearly. -/
theorem sigma_mul_lattice {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    sigma (lattice (c * d) α) (c * z) = c * sigma (lattice d α) z := by
  have hcl : ∀ w, w ∈ lattice d α \ {0} ↔ c * w ∈ lattice (c * d) α \ {0} := fun w ↦
    and_congr (mul_mem_lattice_mul_iff hc).symm (by simp [hc])
  let e : ↥(lattice d α \ {0}) ≃ ↥(lattice (c * d) α \ {0}) :=
    (Equiv.mulLeft₀ c hc).subtypeEquiv hcl
  rw [sigma, sigma, mul_assoc]
  congr 2
  rw [← e.tprod_eq]
  refine tprod_congr fun l ↦ ?_
  change (1 - c * z / (c * l)) * exp (c * z / (c * l) + (c * z) ^ 2 / (2 * (c * l) ^ 2)) = _
  rw [mul_div_mul_left _ _ hc, mul_pow, mul_pow,
    show c ^ 2 * z ^ 2 / (2 * (c ^ 2 * (l : ℂ) ^ 2)) = z ^ 2 / (2 * (l : ℂ) ^ 2) by
      rw [mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]]

/-- **The quasi-periodicity (4.6)** for the first period. -/
theorem sigma_add_first (hd : d ≠ 0) (hα : 0 < α.im) (z : ℂ) :
    sigma (lattice d α) (z + d) =
      -exp (2 * zeta (lattice d α) (d / 2) * (z + d / 2)) * sigma (lattice d α) z := by
  set L := pair d α hd hα with hL
  have h := L.weierstrassSigma_add_coe z ⟨L.ω₁, L.ω₁_mem_lattice⟩ (a := 1) (b := 0)
    (by simp)
  rw [L.quasiPeriod_eq_two_mul_weierstrassZeta] at h
  rw [← coe_lattice_pair hd hα, sigma_coe_lattice, sigma_coe_lattice, zeta_coe_lattice, ← hL,
    show (d : ℂ) = L.ω₁ from rfl, h]
  simp

/-- **The quasi-periodicity (4.6)** for the second period. -/
theorem sigma_add_second (hd : d ≠ 0) (hα : 0 < α.im) (z : ℂ) :
    sigma (lattice d α) (z + α * d) =
      -exp (2 * zeta (lattice d α) (α * d / 2) * (z + α * d / 2)) * sigma (lattice d α) z := by
  set L := pair d α hd hα with hL
  have h := L.weierstrassSigma_add_coe z ⟨L.ω₂, L.ω₂_mem_lattice⟩ (a := 0) (b := 1)
    (by simp)
  rw [L.quasiPeriod_eq_two_mul_weierstrassZeta] at h
  rw [← coe_lattice_pair hd hα, sigma_coe_lattice, sigma_coe_lattice, zeta_coe_lattice, ← hL,
    show (α * d : ℂ) = L.ω₂ from rfl, h]
  simp

/-- **Legendre's identity (4.7)**, `2w₃ η₁ - 2w₁ η₃ = iπ`. -/
theorem legendre (hd : d ≠ 0) (hα : 0 < α.im) :
    α * d * zeta (lattice d α) (d / 2) - d * zeta (lattice d α) (α * d / 2) = I * π := by
  set L := pair d α hd hα with hL
  have him : 0 < (L.ω₂ / L.ω₁).im := by
    rw [show L.ω₂ / L.ω₁ = α from mul_div_cancel_right₀ α hd]
    exact hα
  have h := L.quasiPeriod_legendre him
  rw [L.quasiPeriod_eq_two_mul_weierstrassZeta, L.quasiPeriod_eq_two_mul_weierstrassZeta] at h
  rw [← coe_lattice_pair hd hα, zeta_coe_lattice, zeta_coe_lattice, ← hL,
    show α * d = L.ω₂ from rfl, show d = L.ω₁ from rfl]
  linear_combination h / 2

/-- **The full quasi-periodicity (4.8).** -/
theorem sigma_add_lattice (hd : d ≠ 0) (hα : 0 < α.im) (z : ℂ) (m n : ℤ) :
    sigma (lattice d α) (z + (m * d + n * (α * d))) =
      (-1) ^ (m + n + m * n) *
        exp ((z + (m * d + n * (α * d)) / 2) *
          (2 * m * zeta (lattice d α) (d / 2) + 2 * n * zeta (lattice d α) (α * d / 2))) *
        sigma (lattice d α) z := by
  set L := pair d α hd hα with hL
  have hmem : (m : ℂ) * d + n * (α * d) ∈ L.lattice :=
    PeriodPair.mem_lattice.2 ⟨m, n, rfl⟩
  have h := L.weierstrassSigma_add_coe z ⟨_, hmem⟩ (a := m) (b := n) rfl
  rw [L.quasiPeriod_eq_intCast_mul_add ⟨_, hmem⟩ (m := m) (n := n) rfl,
    L.quasiPeriod_eq_two_mul_weierstrassZeta, L.quasiPeriod_eq_two_mul_weierstrassZeta] at h
  rw [← coe_lattice_pair hd hα, sigma_coe_lattice, sigma_coe_lattice, zeta_coe_lattice,
    zeta_coe_lattice, ← hL, h]
  change _ * cexp ((m * (2 * L.weierstrassZeta (d / 2)) +
    n * (2 * L.weierstrassZeta (α * d / 2))) * (z + (m * d + n * (α * d)) / 2)) * _ = _
  ring_nf

end VoltageDrop
