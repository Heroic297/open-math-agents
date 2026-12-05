import OMAStatements.S_mo_431657
import Mathlib

-- helper lemmas, if you need them, each fully proved

theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  refine ⟨2, 2, 5, ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, 0], 0, 0], ![1, 1, 0, 0, 0], by norm_num, ?_⟩
  rintro ⟨x, y, h⟩
  have h2 : ∀ u v : Fin 2 → ℝ,
      (1 - x 0 * y 1) ^ 2 + (1 - x 1 * y 0) ^ 2 + (x 0 * y 0) ^ 2 ≤
        (1 - u 0 * v 1) ^ 2 + (1 - u 1 * v 0) ^ 2 + (u 0 * v 0) ^ 2 := by
    intro u v
    have := h u v
    simp [Fin.sum_univ_five, Fin.sum_univ_two, dotProduct, Matrix.mulVec] at this
    linarith
  have hpos : 0 < (1 - x 0 * y 1) ^ 2 + (1 - x 1 * y 0) ^ 2 + (x 0 * y 0) ^ 2 := by
    by_contra hneg
    push_neg at hneg
    have s1 := sq_nonneg (1 - x 0 * y 1)
    have s2 := sq_nonneg (1 - x 1 * y 0)
    have s3 := sq_nonneg (x 0 * y 0)
    have a : (1 - x 0 * y 1) ^ 2 = 0 := le_antisymm (by linarith) s1
    have b : (1 - x 1 * y 0) ^ 2 = 0 := le_antisymm (by linarith) s2
    have c : (x 0 * y 0) ^ 2 = 0 := le_antisymm (by linarith) s3
    have a1 : 1 - x 0 * y 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp a
    have b1 : 1 - x 1 * y 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp b
    have c1 : x 0 * y 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp c
    have p : x 0 * y 1 = 1 := by linarith
    have q : x 1 * y 0 = 1 := by linarith
    have : (1 : ℝ) = 0 := by
      linear_combination (x 1 * y 1) * c1 - (x 1 * y 0) * p - q
    norm_num at this
  have key : ∀ ε : ℝ, 0 < ε →
      (1 - x 0 * y 1) ^ 2 + (1 - x 1 * y 0) ^ 2 + (x 0 * y 0) ^ 2 ≤ ε ^ 2 := by
    intro ε hε
    have hne : ε ≠ 0 := hε.ne'
    have h3 : (1 - x 0 * y 1) ^ 2 + (1 - x 1 * y 0) ^ 2 + (x 0 * y 0) ^ 2 ≤
        (1 - ε * (1 / ε)) ^ 2 + (1 - 1 * 1) ^ 2 + (ε * 1) ^ 2 :=
      h2 ![ε, 1] ![1, 1 / ε]
    have e : ε * (1 / ε) = 1 := by field_simp
    have e2 : (1 - ε * (1 / ε)) ^ 2 + (1 - 1 * 1) ^ 2 + (ε * 1) ^ 2 = ε ^ 2 := by
      rw [e]; ring
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (1 - x 0 * y 1) ^ 2 + (1 - x 1 * y 0) ^ 2 + (x 0 * y 0) ^ 2 :=
    ⟨_, rfl⟩
  have hRpos : 0 < R := by rw [hR]; exact hpos
  have hkey : ∀ ε : ℝ, 0 < ε → R ≤ ε ^ 2 := by
    intro ε hε
    rw [hR]
    exact key ε hε
  have hR1 : R + 1 ≠ 0 := (by linarith : (0 : ℝ) < R + 1).ne'
  obtain ⟨ε, hε0, hε1, hεmul⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * (R + 1) = R :=
    ⟨R / (R + 1), div_pos hRpos (by linarith), (div_lt_one (by linarith)).mpr (by linarith),
      by field_simp⟩
  have hr := hkey ε hε0
  nlinarith [mul_pos hε0 (sub_pos.mpr hε1), mul_nonneg hε0.le hRpos.le, hεmul, hr]
