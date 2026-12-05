import OMAStatements.S_mo_235586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235586.main := by
  intro a b
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 1 0 ⟨1, by norm_num⟩
    refine ⟨n, ?_⟩
    linarith
  · rintro ⟨k, rfl⟩ x y ⟨n, hn⟩
    refine ⟨k * n, ?_⟩
    have h1 : (k:ℝ) * x + b - ((k:ℝ) * y + b) = (k:ℝ) * (x - y) := by ring
    rw [h1, hn]
    push_cast
    ring
