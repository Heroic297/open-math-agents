import OMAStatements.S_mo_204275
import Mathlib

open OMA.S_mo_204275

theorem OMA.solution : type_of% @OMA.S_mo_204275.main := by
  intro s t
  have hD : (1 + s ^ 2 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hw : 1 + w s t = 2 / (1 + s ^ 2 + t ^ 2) := by
    unfold w
    field_simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · unfold u v w
    field_simp <;> ring
  · rw [hw]
    unfold u
    field_simp <;> ring
  · rw [hw]
    unfold v
    field_simp <;> ring
