import OMAStatements.S_arxiv_2010_10766
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_10766.main := by
  intro κ hκ
  unfold OMA.S_arxiv_2010_10766.ind1
  have h4 : Real.sinh (4 * κ) = 2 * Real.sinh (2 * κ) * Real.cosh (2 * κ) := by
    rw [← Real.sinh_two_mul]
    congr 1
    ring
  rw [h4]
  have hs : 2 * κ ≤ Real.sinh (2 * κ) := Real.self_le_sinh_iff.mpr (by linarith)
  have hsc : Real.sinh (2 * κ) < Real.cosh (2 * κ) := Real.sinh_lt_cosh _
  have hsq : Real.cosh (2 * κ) ^ 2 - Real.sinh (2 * κ) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  generalize Real.sinh (2 * κ) = s at *
  generalize Real.cosh (2 * κ) = c at *
  have hc : 4 < c := by linarith
  have hs0 : 0 < s := by linarith
  have hκ0 : 0 < κ := by linarith
  have hκc : 2 * κ ≤ c := by linarith
  have hs95 : 0.95 * c ≤ s := by
    have h1 : (0.95 * c) ^ 2 ≤ s ^ 2 := by nlinarith
    nlinarith
  have hc3 : 0 < c ^ 3 := by positivity
  have A : 7.6 * κ * c ^ 4 ≤ 8 * κ * c ^ 3 * s := by
    have := mul_le_mul_of_nonneg_left hs95 (show 0 ≤ 8 * κ * c ^ 3 by positivity)
    nlinarith [this]
  have B : 8 * κ ^ 2 * c ^ 2 ≤ 4 * κ * c ^ 3 := by
    have := mul_le_mul_of_nonneg_left hκc (show 0 ≤ 4 * κ * c ^ 2 by positivity)
    nlinarith [this]
  have C : 28 * κ ^ 2 ≤ 14 * κ * c := by
    have := mul_le_mul_of_nonneg_left hκc (show 0 ≤ 14 * κ by positivity)
    nlinarith [this]
  have D : 0 ≤ 7.6 * c ^ 4 - 4 * c ^ 3 - 14 * c := by
    have h1 : 4 * c ^ 3 ≤ c ^ 4 := by
      have := mul_le_mul_of_nonneg_right hc.le hc3.le
      nlinarith [this]
    have h2 : 14 * c ≤ c ^ 3 := by
      have h3 : 14 ≤ c ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ c by linarith)
      nlinarith [this]
    nlinarith
  have E : 2 * (7.6 * c ^ 4 - 4 * c ^ 3 - 14 * c)
      ≤ κ * (7.6 * c ^ 4 - 4 * c ^ 3 - 14 * c) :=
    mul_le_mul_of_nonneg_right hκ.le D
  have F : 0 < 5.2 * c ^ 4 - 16 * c ^ 3 - 28 * c := by
    have h1 : 4 * c ^ 3 ≤ c ^ 4 := by
      have := mul_le_mul_of_nonneg_right hc.le hc3.le
      nlinarith [this]
    have h2 : 16 * c ≤ c ^ 3 := by
      have h3 : 16 ≤ c ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ c by linarith)
      nlinarith [this]
    nlinarith
  have G : 0 ≤ 24 * κ * s := by positivity
  have H : 0 ≤ 2 * κ * (2 * s * c) := by
    have : 0 < c := by linarith
    positivity
  have I : 9 < 19 * c ^ 2 := by nlinarith
  nlinarith [A, B, C, E, F, G, H, I]
