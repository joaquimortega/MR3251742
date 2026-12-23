/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import VoltageDrop.Location.Derivative
public import VoltageDrop.Location.Tile

/-!
# The square lattice: signs of the derivatives

The first proof of Section 6: `v_y` is harmonic, vanishes on the lines of symmetry and has a sign on
the arcs. See `blueprint/D_location.md`.
-/

open Complex Set Metric Filter Topology
open scoped InnerProductSpace Laplacian Real ComplexConjugate

@[expose] public noncomputable section

namespace VoltageDrop

variable {ε : ℝ} {u : ℂ → ℝ}

/-- The square lattice is the lattice of the first case of (4.3). -/
private theorem squareLattice_eq : squareLattice = lattice ((1 : ℝ) : ℂ) I := by
  simp [squareLattice]

private theorem one_mem_square : (1 : ℂ) ∈ squareLattice := ⟨1, 0, by simp⟩

private theorem I_mem_square : I ∈ squareLattice := ⟨0, 1, by simp⟩

private theorem conj_mem_square {z : ℂ} : conj z ∈ squareLattice ↔ z ∈ squareLattice := by
  rw [squareLattice_eq]; exact IsParam.square.conj_mem_iff

private theorem I_mul_mem_square {z : ℂ} : I * z ∈ squareLattice ↔ z ∈ squareLattice := by
  rw [squareLattice_eq]; exact IsParam.square.mul_mem_iff

private theorem locFinite_square : LocFinite squareLattice := by
  rw [squareLattice_eq]; exact IsParam.square.locFinite

/-- A point of the quarter `[0, 1/2]²` is far from the centres of the pads other than `0`. -/
private theorem half_le_norm_sub_square {z a : ℂ} (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1 / 2)
    (h2 : 0 ≤ z.im) (h3 : z.im ≤ 1 / 2) (ha : a ∈ squareLattice) (ha0 : a ≠ 0) :
    1 / 2 ≤ ‖z - a‖ := by
  have key : ∀ (k : ℤ) (x : ℝ), 0 ≤ x → x ≤ 1 / 2 → k ≠ 0 → 1 / 2 ≤ |x - k| := by
    intro k x hx hx' hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      exact le_trans (by linarith) (le_abs_self _)
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  obtain ⟨m, n, rfl⟩ := ha
  by_cases hm : m = 0
  · have hn : n ≠ 0 := fun hn ↦ ha0 (by simp [hm, hn])
    refine (key n _ h2 h3 hn).trans (le_of_eq_of_le ?_ (abs_im_le_norm _))
    simp
  · refine (key m _ h0 h1 hm).trans (le_of_eq_of_le ?_ (abs_re_le_norm _))
    simp

/-- The derivative in the direction of the real axis vanishes on the vertical lines of symmetry
`x = 0` and `x = 1/2`. -/
private theorem fderiv_eq_zero_square (hu : IsVoltage squareLattice ε u) (hε : 0 < ε) {z c : ℂ}
    (hc : c ∈ squareLattice) (hz : z ∈ region squareLattice ε) (hsym : -conj z + c = z) :
    fderiv ℝ u z (-1) = 0 := by
  have h := hu.fderiv_isometry locFinite_square ⟨1, one_mem_square⟩ hε
    (conjLIE.trans (LinearIsometryEquiv.neg ℝ)) c (fun w ↦ by
      change -conj w + c ∈ squareLattice ↔ w ∈ squareLattice
      rw [squareLattice_eq] at hc ⊢
      rw [add_mem_lattice_iff hc, neg_mem_lattice_iff, IsParam.square.conj_mem_iff]) hz 1
  change fderiv ℝ u (-conj z + c) (-conj 1) = fderiv ℝ u z 1 at h
  rw [hsym, map_one, map_neg] at h
  rw [map_neg]
  linarith

/-- **Section 6, square lattice**: in the quarter `[0, 1/2]²` of the cell the voltage decreases in
the direction of the real axis. -/
theorem IsVoltage.fderiv_one_nonpos_square (hu : IsVoltage squareLattice ε u) (hε : 0 < ε)
    (hε' : ε < 1 / 2) {z : ℂ} (hz : z ∈ region squareLattice ε) (h0 : 0 ≤ z.re)
    (h1 : z.re ≤ 1 / 2) (h2 : 0 ≤ z.im) (h3 : z.im ≤ 1 / 2) : fderiv ℝ u z 1 ≤ 0 := by
  have hP := locFinite_square
  have hne : squareLattice.Nonempty := ⟨1, one_mem_square⟩
  set K : Set ℂ := {z | (0 ≤ z.re ∧ z.re ≤ 1 / 2) ∧ (0 ≤ z.im ∧ z.im ≤ 1 / 2) ∧ ε ≤ ‖z‖}
  have hK : IsCompact K := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).reProdIm
      (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2))).of_isClosed_subset ?_ fun w hw ↦
      ⟨hw.1, hw.2.1⟩
    exact ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_re continuous_const)).inter
      (((isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_im continuous_const)).inter
        (isClosed_le continuous_const continuous_norm))
  have hKP : ∀ w ∈ K, ∀ a ∈ squareLattice, ε ≤ ‖w - a‖ := by
    intro w hw a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hw.2.2
    · exact hε'.le.trans
        (half_le_norm_sub_square hw.1.1 hw.1.2 hw.2.1.1 hw.2.1.2 ha ha0)
  have h0mem : (0 : ℂ) ∈ squareLattice := by rw [squareLattice_eq]; exact zero_mem_lattice
  have hmemK : ∀ w ∈ region squareLattice ε, 0 ≤ w.re → w.re ≤ 1 / 2 → 0 ≤ w.im →
      w.im ≤ 1 / 2 → w ∈ K ∩ region squareLattice ε := fun w hw a b c e ↦
    ⟨⟨⟨a, b⟩, ⟨c, e⟩, by simpa using (mem_region_iff.1 hw 0 h0mem).le⟩, hw⟩
  have key := hu.fderiv_nonneg_of_forall_not_isMinOn hP hε (K := K) (v := -1)
    (p := fun w ↦ 1 - (w.re - 0) ^ 2)
    (by
      rw [squareLattice_eq]
      exact IsParam.square.two_mul_lt_norm_sub hε')
    hK hKP (by fun_prop)
    (fun w hw ↦ by
      have h1 := hw.1.1
      have h2 := hw.1.2
      nlinarith)
    (fun w hw a ha hwa ↦ by
      rcases eq_or_ne a 0 with rfl | ha0
      · simpa [Complex.inner] using hw.1.1
      · have := half_le_norm_sub_square hw.1.1 hw.1.2 hw.2.1.1 hw.2.1.2 ha ha0
        linarith)
    (by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rintro w ⟨hwK, hw⟩ hneg hmin
      rcases hwK.1.1.eq_or_lt with hx0 | hx0
      · have hs : -conj w + 0 = w := Complex.ext (by simp [← hx0]) (by simp)
        rw [fderiv_eq_zero_square hu hε h0mem hw hs, ← hx0] at hneg
        linarith
      rcases hwK.1.2.eq_or_lt with hx1 | hx1
      · have hs : -conj w + 1 = w := Complex.ext (by simp [hx1]; norm_num) (by simp)
        rw [fderiv_eq_zero_square hu hε one_mem_square hw hs, hx1] at hneg
        linarith
      refine hu.not_isLocalMin_fderiv_add hP hw (-1) hδ 1 0 reCLM (by simp) ?_
      have hU : IsOpen (region squareLattice ε ∩
          ({y | 0 < y.re ∧ y.re < 1 / 2} ∩ {y | -(1 / 2) < y.im ∧ y.im < 1})) :=
        (hP.isOpen_region ε).inter
          (((isOpen_lt continuous_const continuous_re).inter
            (isOpen_lt continuous_re continuous_const)).inter
            ((isOpen_lt continuous_const continuous_im).inter
              (isOpen_lt continuous_im continuous_const)))
      have hwU := hwK.2.1
      filter_upwards [hU.mem_nhds ⟨hw, ⟨hx0, hx1⟩, by linarith [hwU.1], by linarith [hwU.2]⟩]
      rintro y ⟨hy, ⟨hy0, hy1⟩, hy2, hy3⟩
      have refl : ∀ c ∈ squareLattice, 0 ≤ (conj y + c).re → (conj y + c).re ≤ 1 / 2 →
          0 ≤ (conj y + c).im → (conj y + c).im ≤ 1 / 2 → (conj y + c).re = y.re →
          fderiv ℝ u w (-1) + δ * (1 - (w.re - 0) ^ 2) ≤
            fderiv ℝ u y (-1) + δ * (1 - (y.re - 0) ^ 2) := by
        intro c hc a b e f g
        have hT : ∀ x, conjLIE x + c ∈ squareLattice ↔ x ∈ squareLattice := fun x ↦ by
          rw [conjLIE_apply]
          rw [squareLattice_eq] at hc ⊢
          rw [add_mem_lattice_iff hc, IsParam.square.conj_mem_iff]
        have hmem := (mem_region_isometry_iff (ε := ε) conjLIE c hT).2 hy
        have hd := hu.fderiv_isometry hP hne hε conjLIE c hT hy (-1)
        rw [conjLIE_apply, conjLIE_apply, map_neg, map_one] at hd
        rw [conjLIE_apply] at hmem
        have := isMinOn_iff.1 hmin _ (hmemK _ hmem a b e f)
        rwa [hd, g] at this
      change fderiv ℝ u w (-1) + δ * (1 - (w.re - 0) ^ 2) ≤
        fderiv ℝ u y (-1) + δ * (1 - (y.re - 0) ^ 2)
      rcases lt_or_ge y.im 0 with hneg' | hnn
      · refine refl 0 h0mem ?_ ?_ ?_ ?_ (by simp) <;> simp <;> linarith
      rcases le_or_gt y.im (1 / 2) with hle | hgt
      · exact isMinOn_iff.1 hmin _ (hmemK _ hy hy0.le hy1.le hnn hle)
      · refine refl I I_mem_square ?_ ?_ ?_ ?_ (by simp) <;> simp <;> linarith)
  have := key z (hmemK z hz h0 h1 h2 h3)
  rw [map_neg] at this
  linarith

/-- **Section 6, square lattice**: in the quarter `[0, 1/2]²` of the cell the voltage decreases in
the direction of the imaginary axis. -/
theorem IsVoltage.fderiv_I_nonpos_square (hu : IsVoltage squareLattice ε u) (hε : 0 < ε)
    (hε' : ε < 1 / 2) {z : ℂ} (hz : z ∈ region squareLattice ε) (h0 : 0 ≤ z.re)
    (h1 : z.re ≤ 1 / 2) (h2 : 0 ≤ z.im) (h3 : z.im ≤ 1 / 2) : fderiv ℝ u z I ≤ 0 := by
  have hT : ∀ w, conjLIE.trans (rotation (Circle.exp (π / 2))) w + 0 ∈ squareLattice ↔
      w ∈ squareLattice := fun w ↦ by
    have e : conjLIE.trans (rotation (Circle.exp (π / 2))) w = I * conj w := by
      simp [rotation_apply, Circle.coe_exp, exp_pi_div_two_mul_I]
    rw [add_zero, e, I_mul_mem_square, conj_mem_square]
  have e : ∀ w, conjLIE.trans (rotation (Circle.exp (π / 2))) w = I * conj w := fun w ↦ by
    simp [rotation_apply, Circle.coe_exp, exp_pi_div_two_mul_I]
  have hmem := (mem_region_isometry_iff (ε := ε) _ 0 hT).2 hz
  have hd := hu.fderiv_isometry locFinite_square ⟨1, one_mem_square⟩ hε _ 0 hT hz I
  rw [add_zero, e] at hmem
  rw [add_zero, e, e, conj_I, mul_neg, I_mul_I, neg_neg] at hd
  rw [← hd]
  exact hu.fderiv_one_nonpos_square hε hε' hmem (by simpa using h2) (by simpa using h3)
    (by simpa using h0) (by simpa using h1)

end VoltageDrop
