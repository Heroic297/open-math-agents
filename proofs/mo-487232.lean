import OMAStatements.S_mo_487232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have hconv : IsPathConnected (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    (convex_univ).isPathConnected ⟨0, Set.mem_univ _⟩
  have hf : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (x, u x)) :=
    continuous_id.prodMk hu
  have himg := hconv.image hf
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => (x, u x)) '' Set.univ
      = {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} := by
    ext p
    constructor
    · rintro ⟨x, _, rfl⟩
      simp
    · intro hp
      have hp' : p.2 = u p.1 := hp
      exact ⟨p.1, Set.mem_univ _, Prod.ext rfl hp'.symm⟩
  rw [heq] at himg
  exact himg
