/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Hexagon.Lattice
import VoltageDrop.Lattice.Pair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume

/-!
# The areal density of the pads

Section 2: in the three arrangements there is one pad per unit of area, so the areal density of pads
of radius `ε` is `π ε²`. The points of a lattice in a large disc are counted with the covolume of
the lattice; the vertices of the hexagonal tiling are those of a triangular lattice without those of
a sublattice of index `3`. See `blueprint/G_theorems.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

/-- The number of points of `P` in a large disc divided by the area of the disc tends to `1`. -/
def HasUnitDensity (P : Set ℂ) : Prop :=
  Tendsto (fun R : ℝ ↦ ((P ∩ closedBall 0 R).ncard : ℝ) / (π * R ^ 2)) atTop (𝓝 1)

/-- A disc contains finitely many points of a lattice. -/
private lemma finite_lattice_inter_closedBall {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) (R : ℝ) :
    (lattice d α ∩ closedBall 0 R).Finite := by
  rw [← coe_lattice_pair hd hα, inter_comm]
  exact Metric.finite_isBounded_inter_isClosed
    (isDiscrete_iff_discreteTopology.2 (inferInstanceAs
      (DiscreteTopology (pair d α hd hα).lattice)))
    isBounded_closedBall (pair d α hd hα).isClosed_lattice

/-- The covolume of the lattice (4.2). -/
private lemma covolume_lattice_pair {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) :
    ZLattice.covolume (pair d α hd hα).lattice = ‖d‖ ^ 2 * α.im := by
  rw [PeriodPair.covolume_lattice]
  change |(conj d * (α * d)).im| = _
  have h : conj d * (α * d) = (‖d‖ ^ 2 : ℝ) * α := by
    rw [ofReal_pow, ← conj_mul']
    ring
  rw [h, im_ofReal_mul, abs_of_nonneg (by positivity)]

/-- The number of points of a lattice in a large disc divided by the area of the disc tends to the
inverse of the area of the cell. -/
theorem tendsto_ncard_lattice {d α : ℂ} (hd : d ≠ 0) (hα : 0 < α.im) :
    Tendsto (fun R : ℝ ↦ ((lattice d α ∩ closedBall 0 R).ncard : ℝ) / (π * R ^ 2)) atTop
      (𝓝 (1 / (‖d‖ ^ 2 * α.im))) := by
  set L := (pair d α hd hα).lattice with hL
  have hball : {x : ℂ | x ∈ univ ∧ ‖x‖ ^ 2 ≤ 1} = closedBall 0 1 := by
    ext x
    simp
  have key := ZLattice.covolume.tendsto_card_le_div' L (X := univ) (F := fun x : ℂ ↦ ‖x‖ ^ 2)
    (fun _ _ _ _ ↦ mem_univ _)
    (fun x r hr ↦ by
      rw [Complex.finrank_real_complex, norm_smul, Real.norm_of_nonneg hr, mul_pow])
    (by rw [hball]; exact isBounded_closedBall)
    (by rw [hball]; exact measurableSet_closedBall)
    (by rw [hball, frontier_closedBall _ one_ne_zero]
        exact MeasureTheory.Measure.addHaar_sphere _ _ _)
  have hvol : MeasureTheory.volume.real (closedBall (0 : ℂ) 1) = π := by
    simp [MeasureTheory.measureReal_def, Complex.volume_closedBall]
  rw [hball, hvol, covolume_lattice_pair hd hα] at key
  have h2 := (key.comp (tendsto_pow_atTop two_ne_zero)).div_const π
  have hlim : π / (‖d‖ ^ 2 * α.im) / π = 1 / (‖d‖ ^ 2 * α.im) := by
    rw [div_right_comm, div_self Real.pi_ne_zero]
  rw [hlim] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hset : {x : ℂ | x ∈ univ ∧ ‖x‖ ^ 2 ≤ R ^ 2} ∩ (L : Set ℂ) =
      lattice d α ∩ closedBall 0 R := by
    rw [hL, coe_lattice_pair hd hα, inter_comm]
    congr 1
    ext x
    simp [pow_le_pow_iff_left₀ (norm_nonneg x) hR two_ne_zero]
  rw [Function.comp_apply, hset, Nat.card_coe_set_eq, div_div, mul_comm (R ^ 2)]

/-- The two lattices of (4.3) have one point per unit of area. -/
theorem IsParam.hasUnitDensity {q : ℕ} {d : ℝ} {α : ℂ} (h : IsParam q d α) :
    HasUnitDensity (lattice d α) := by
  have key := tendsto_ncard_lattice (d := (d : ℂ)) (α := α) (ofReal_ne_zero.2 h.pos.ne') h.im_pos
  rwa [norm_real, Real.norm_of_nonneg h.pos.le, h.sq_mul_im, div_one] at key

/-- The density of the points of the square lattice with side `s`. -/
theorem tendsto_ncard_square {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ ↦ ((lattice s I ∩ closedBall 0 R).ncard : ℝ) / (π * R ^ 2)) atTop
      (𝓝 (1 / s ^ 2)) := by
  have h := tendsto_ncard_lattice (α := I) (ofReal_ne_zero.2 hs.ne') (by simp)
  rwa [norm_real, Real.norm_of_nonneg hs.le, I_im, mul_one] at h

/-- The density of the points of the triangular lattice with side `s`. -/
theorem tendsto_ncard_triangular {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ ↦ ((lattice s (exp (π / 3 * I)) ∩ closedBall 0 R).ncard : ℝ) /
      (π * R ^ 2)) atTop (𝓝 (2 / (√3 * s ^ 2))) := by
  have h := tendsto_ncard_lattice (ofReal_ne_zero.2 hs.ne') IsParam.triangular.im_pos
  have hv : 1 / (s ^ 2 * (√3 / 2)) = 2 / (√3 * s ^ 2) := by field_simp
  rwa [norm_real, Real.norm_of_nonneg hs.le, im_exp_pi_div_three, hv] at h

/-- The density of the vertices of the hexagonal tiling with side `s`. -/
theorem tendsto_ncard_hexagonal {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ ↦ (((lattice s (exp (π / 3 * I)) \
      lattice (√3 * s * exp (π / 6 * I)) (exp (π / 3 * I))) ∩ closedBall 0 R).ncard : ℝ) /
        (π * R ^ 2)) atTop (𝓝 (4 / (3 * √3 * s ^ 2))) := by
  set α : ℂ := exp (π / 3 * I)
  have hα' : 0 < α.im := IsParam.triangular.im_pos
  set g : ℂ := √3 * s * exp (π / 6 * I) with hg
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hgn : ‖g‖ = √3 * s := by
    rw [hg, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg hs.le, norm_exp_pi_div_six, mul_one]
  have hg0 : g ≠ 0 := norm_ne_zero_iff.1 (by rw [hgn]; positivity)
  have hsub : lattice g α ⊆ lattice s α := lattice_sqrt_three_mul_subset _
  have h1 := tendsto_ncard_lattice hs0 hα'
  have h2 := tendsto_ncard_lattice hg0 hα'
  have him : α.im = √3 / 2 := im_exp_pi_div_three
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlim : 1 / (‖(s : ℂ)‖ ^ 2 * α.im) - 1 / (‖g‖ ^ 2 * α.im) = 4 / (3 * √3 * s ^ 2) := by
    rw [norm_real, Real.norm_of_nonneg hs.le, hgn, him, mul_pow, h3]
    field_simp
    ring
  have h4 := h1.sub h2
  rw [hlim] at h4
  refine h4.congr fun R ↦ ?_
  have hsub' : lattice g α ∩ closedBall 0 R ⊆ lattice s α ∩ closedBall 0 R :=
    inter_subset_inter_left _ hsub
  have hfin := finite_lattice_inter_closedBall hg0 hα' R
  have hdist : (lattice s α \ lattice g α) ∩ closedBall 0 R =
      (lattice s α ∩ closedBall 0 R) \ (lattice g α ∩ closedBall 0 R) := by
    ext z
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [hdist, ncard_sdiff hsub' hfin,
    Nat.cast_sub (ncard_le_ncard hsub' (finite_lattice_inter_closedBall hs0 hα' R)), sub_div]

/-- The hexagonal arrangement has one pad per unit of area. -/
theorem hasUnitDensity_hexagonalVertices : HasUnitDensity hexagonalVertices := by
  have key := tendsto_ncard_hexagonal hexSide_pos
  have h : 4 / (3 * √3 * hexSide ^ 2) = 1 := by
    rw [hexSide_sq]
    field_simp
  rwa [h] at key

end VoltageDrop
