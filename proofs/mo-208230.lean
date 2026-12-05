import OMAStatements.S_mo_208230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208230.main := by
  intro α inst μ f s hmeas hdisj heq
  have h1 : μ (s ∪ f ⁻¹' s) = μ s + μ (f ⁻¹' s) :=
    MeasureTheory.measure_union hdisj hmeas
  rw [heq] at h1
  calc μ s + μ s = μ (s ∪ f ⁻¹' s) := h1.symm
    _ ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
