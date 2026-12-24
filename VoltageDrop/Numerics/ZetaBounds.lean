/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Bounds for `ζ(3)` and `ζ(5)`

The sum of the first `25` terms, and bounds of the tail by telescoping series: rational functions of
`x = n + 1/2` whose differences bound the terms. See `blueprint/F_numerics.md`.
-/

open Filter Topology

@[expose] public noncomputable section

namespace VoltageDrop

/-- The bounds of a series of nonnegative terms from a telescoping bound of its tail. -/
private theorem tsum_mem_of_telescope {f G H : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n)
    (hG : Tendsto G atTop (𝓝 0))
    (hH0 : ∀ n, 0 ≤ H n)
    (hGf : ∀ n, G n - G (n + 1) ≤ f n) (hfH : ∀ n, f n ≤ H n - H (n + 1)) (N : ℕ) :
    ∑' n, f n ∈ Set.Icc (∑ i ∈ Finset.range N, f i + G N) (∑ i ∈ Finset.range N, f i + H N) := by
  have htel (F : ℕ → ℝ) (m : ℕ) :
      ∑ i ∈ Finset.range m, (F (N + i) - F (N + i + 1)) = F N - F (N + m) :=
    Finset.sum_range_sub' (fun i ↦ F (N + i)) m
  constructor
  · have hlim : Tendsto (fun m ↦ ∑ i ∈ Finset.range N, f i + (G N - G (N + m))) atTop
        (𝓝 (∑ i ∈ Finset.range N, f i + (G N - 0))) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.sub ?_)
      exact (hG.comp (tendsto_add_atTop_nat N)).congr fun m ↦ by simp [add_comm]
    rw [sub_zero] at hlim
    refine le_of_tendsto' hlim fun m ↦ ?_
    refine le_trans ?_ (hf.sum_le_tsum (Finset.range (N + m)) fun i _ ↦ hf0 i)
    rw [Finset.sum_range_add, ← htel]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hGf _)
  · refine Real.tsum_le_of_sum_range_le hf0 fun m ↦ ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_add_left m N)) fun i _ _ ↦ hf0 i).trans ?_
    rw [Finset.sum_range_add]
    refine add_le_add le_rfl ((Finset.sum_le_sum fun i _ ↦ hfH (N + i)).trans ?_)
    rw [htel]
    exact sub_le_self _ (hH0 _)

/-- `a / (n + 1/2)^k` tends to `0`. -/
private theorem tendsto_inv_half (k : ℕ) (hk : k ≠ 0) (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a / ((n : ℝ) + 1 / 2) ^ k) atTop (𝓝 0) := by
  refine Tendsto.div_atTop tendsto_const_nhds ((tendsto_pow_atTop hk).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- The telescoping lower bound of the tail of `ζ(3)`, at `x = N + 1/2`. -/
private def lower₃ (x : ℝ) : ℝ := 1 / 2 / x ^ 2 - 1 / 8 / x ^ 4

/-- The telescoping upper bound of the tail of `ζ(3)`, at `x = N + 1/2`. -/
private def upper₃ (x : ℝ) : ℝ := 1 / 2 / x ^ 2 - 1 / 8 / x ^ 4 + 7 / 96 / x ^ 6

/-- The telescoping lower bound of the tail of `ζ(5)`, at `x = N + 1/2`. -/
private def lower₅ (x : ℝ) : ℝ := 1 / 4 / x ^ 4 - 5 / 24 / x ^ 6

/-- The telescoping upper bound of the tail of `ζ(5)`, at `x = N + 1/2`. -/
private def upper₅ (x : ℝ) : ℝ := 1 / 4 / x ^ 4 - 5 / 24 / x ^ 6 + 49 / 192 / x ^ 8

/-- The differences of `lower₃` are at most the terms of `ζ(3)`. -/
private theorem lower₃_step {t : ℝ} (ht : 0 ≤ t) :
    lower₃ (t + 1 / 2) - lower₃ (t + 1 + 1 / 2) ≤ 1 / (t + 1) ^ 3 := by
  have e : 1 / (t + 1) ^ 3 - (lower₃ (t + 1 / 2) - lower₃ (t + 1 + 1 / 2)) =
      (112 * t ^ 4 + 448 * t ^ 3 + 656 * t ^ 2 + 416 * t + 97) /
        ((t + 1) ^ 3 * (2 * t + 1) ^ 4 * (2 * t + 3) ^ 4) := by
    unfold lower₃
    rw [show t + 1 / 2 = (2 * t + 1) / 2 by ring, show t + 1 + 1 / 2 = (2 * t + 3) / 2 by ring]
    have : 2 * t + 1 ≠ 0 := by positivity
    have : 2 * t + 3 ≠ 0 := by positivity
    have : t + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

/-- The differences of `upper₃` are at least the terms of `ζ(3)`. -/
private theorem upper₃_step {t : ℝ} (ht : 0 ≤ t) :
    1 / (t + 1) ^ 3 ≤ upper₃ (t + 1 / 2) - upper₃ (t + 1 + 1 / 2) := by
  have e : upper₃ (t + 1 / 2) - upper₃ (t + 1 + 1 / 2) - 1 / (t + 1) ^ 3 =
      (7936 * t ^ 6 + 47616 * t ^ 5 + 118608 * t ^ 4 + 156992 * t ^ 3 + 116520 * t ^ 2 +
          46032 * t + 7573) /
        (3 * (t + 1) ^ 3 * (2 * t + 1) ^ 6 * (2 * t + 3) ^ 6) := by
    unfold upper₃
    rw [show t + 1 / 2 = (2 * t + 1) / 2 by ring, show t + 1 + 1 / 2 = (2 * t + 3) / 2 by ring]
    have : 2 * t + 1 ≠ 0 := by positivity
    have : 2 * t + 3 ≠ 0 := by positivity
    have : t + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

/-- The differences of `lower₅` are at most the terms of `ζ(5)`. -/
private theorem lower₅_step {t : ℝ} (ht : 0 ≤ t) :
    lower₅ (t + 1 / 2) - lower₅ (t + 1 + 1 / 2) ≤ 1 / (t + 1) ^ 5 := by
  have e : 1 / (t + 1) ^ 5 - (lower₅ (t + 1 / 2) - lower₅ (t + 1 + 1 / 2)) =
      (25088 * t ^ 8 + 200704 * t ^ 7 + 699392 * t ^ 6 + 1386496 * t ^ 5 + 1710800 * t ^ 4 +
          1346368 * t ^ 3 + 660632 * t ^ 2 + 185008 * t + 22667) /
        (3 * (t + 1) ^ 5 * (2 * t + 1) ^ 6 * (2 * t + 3) ^ 6) := by
    unfold lower₅
    rw [show t + 1 / 2 = (2 * t + 1) / 2 by ring, show t + 1 + 1 / 2 = (2 * t + 3) / 2 by ring]
    have : 2 * t + 1 ≠ 0 := by positivity
    have : 2 * t + 3 ≠ 0 := by positivity
    have : t + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

/-- The differences of `upper₅` are at least the terms of `ζ(5)`. -/
private theorem upper₅_step {t : ℝ} (ht : 0 ≤ t) :
    1 / (t + 1) ^ 5 ≤ upper₅ (t + 1 / 2) - upper₅ (t + 1 + 1 / 2) := by
  have e : upper₅ (t + 1 / 2) - upper₅ (t + 1 + 1 / 2) - 1 / (t + 1) ^ 5 =
      (952320 * t ^ 10 + 9523200 * t ^ 9 + 42968832 * t ^ 8 + 115193856 * t ^ 7 +
          203207552 * t ^ 6 + 246490368 * t ^ 5 + 208239936 * t ^ 4 + 121006336 * t ^ 3 +
          46294368 * t ^ 2 + 10531008 * t + 1081757) /
        (3 * (t + 1) ^ 5 * (2 * t + 1) ^ 8 * (2 * t + 3) ^ 8) := by
    unfold upper₅
    rw [show t + 1 / 2 = (2 * t + 1) / 2 by ring, show t + 1 + 1 / 2 = (2 * t + 3) / 2 by ring]
    have : 2 * t + 1 ≠ 0 := by positivity
    have : 2 * t + 3 ≠ 0 := by positivity
    have : t + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

/-- `∑ (n + 1)^{-k}` converges for `k > 1`. -/
theorem summable_one_div_add_one_pow {k : ℕ} (hk : 1 < k) :
    Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ k := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 hk)
  simpa using h

/-- `ζ(3) = 1.2020569031595…`. -/
theorem zeta_three_mem :
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 ∈ Set.Icc (1.202056902 : ℝ) 1.202056903161 := by
  have h := tsum_mem_of_telescope (f := fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 3)
    (G := fun n : ℕ ↦ lower₃ (n + 1 / 2)) (H := fun n : ℕ ↦ upper₃ (n + 1 / 2))
    (summable_one_div_add_one_pow (by norm_num)) (fun n ↦ by positivity)
    (by
      have := (tendsto_inv_half 2 (by norm_num) (1 / 2)).sub
        (tendsto_inv_half 4 (by norm_num) (1 / 8))
      simpa [lower₃] using this)
    (fun n ↦ by
      have : (1 / 2 : ℝ) ≤ n + 1 / 2 := le_add_of_nonneg_left n.cast_nonneg
      have : (0 : ℝ) < (n + 1 / 2) ^ 2 := by positivity
      have h3 : (1 / 4 : ℝ) ≤ (n + 1 / 2) ^ 2 := by nlinarith
      have e : upper₃ (n + 1 / 2) = (48 * (n + 1 / 2 : ℝ) ^ 4 - 12 * (n + 1 / 2) ^ 2 + 7) /
          (96 * (n + 1 / 2) ^ 6) := by
        unfold upper₃
        have : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
        generalize (n : ℝ) + 1 / 2 = x at this ⊢
        field_simp
        ring
      rw [e]
      exact div_nonneg (by nlinarith) (by positivity))
    (fun n ↦ by
      rw [Nat.cast_add_one]
      exact lower₃_step n.cast_nonneg)
    (fun n ↦ by
      rw [Nat.cast_add_one]
      exact upper₃_step n.cast_nonneg) 25
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  all_goals norm_num [Finset.sum_range_succ, lower₃, upper₃]

/-- `ζ(5) = 1.0369277551433…`. -/
theorem zeta_five_mem :
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5 ∈ Set.Icc (1.036927755137 : ℝ) 1.036927755148 := by
  have h := tsum_mem_of_telescope (f := fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 5)
    (G := fun n : ℕ ↦ lower₅ (n + 1 / 2)) (H := fun n : ℕ ↦ upper₅ (n + 1 / 2))
    (summable_one_div_add_one_pow (by norm_num)) (fun n ↦ by positivity)
    (by
      have := (tendsto_inv_half 4 (by norm_num) (1 / 4)).sub
        (tendsto_inv_half 6 (by norm_num) (5 / 24))
      simpa [lower₅] using this)
    (fun n ↦ by
      have : (1 / 2 : ℝ) ≤ n + 1 / 2 := le_add_of_nonneg_left n.cast_nonneg
      have : (1 / 4 : ℝ) ≤ (n + 1 / 2) ^ 2 := by nlinarith
      have e : upper₅ (n + 1 / 2) = (48 * (n + 1 / 2 : ℝ) ^ 4 - 40 * (n + 1 / 2) ^ 2 + 49) /
          (192 * (n + 1 / 2) ^ 8) := by
        unfold upper₅
        have : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
        generalize (n : ℝ) + 1 / 2 = x at this ⊢
        field_simp
        ring
      rw [e]
      exact div_nonneg (by nlinarith [sq_nonneg ((n + 1 / 2 : ℝ) ^ 2 - 5 / 12)]) (by positivity))
    (fun n ↦ by
      rw [Nat.cast_add_one]
      exact lower₅_step n.cast_nonneg)
    (fun n ↦ by
      rw [Nat.cast_add_one]
      exact upper₅_step n.cast_nonneg) 25
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  all_goals norm_num [Finset.sum_range_succ, lower₅, upper₅]

end VoltageDrop
