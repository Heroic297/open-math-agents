import OMAStatements.S_mo_56400
import Mathlib

open OMA.S_mo_56400

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  have hL : (0:ℝ) < C + 1 := by linarith
  refine ⟨C + 1, hL, ?_, ?_⟩
  · simp
  · have hs : 0 < Real.sqrt (C + 1) := Real.sqrt_pos.mpr hL
    have hfrac : C / (C + 1) < 1 := by
      rw [div_lt_one hL]
      linarith
    have h := mul_lt_mul_of_pos_right hfrac hs
    rw [one_mul] at h
    linarith
