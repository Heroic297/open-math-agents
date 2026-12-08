import OMAStatements.S_mo_284929
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284929.main) := by
  intro h
  have h4 := h 4 (by norm_num)
  norm_num at h4
