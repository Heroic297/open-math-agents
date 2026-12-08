import OMAStatements.S_mo_356036
import Mathlib

open OMA.S_mo_356036
open scoped ContDiff

noncomputable def OMA.rotLift (a : ℝ) : OMA.S_mo_356036.CircleDiffeoLift where
  map := OrderIso.addRight a
  smooth := by
    have h : (⇑(OrderIso.addRight a) : ℝ → ℝ) = fun x => x + a := by
      funext x
      simp
    rw [h]
    exact contDiff_id.add contDiff_const
  smoothInverse := by
    have h : (⇑(OrderIso.addRight a).symm : ℝ → ℝ) = fun x => x - a := by
      funext x
      apply (OrderIso.addRight a).injective
      rw [OrderIso.apply_symm_apply]
      simp
    rw [h]
    exact contDiff_id.sub contDiff_const
  commuteInt := by
    intro t k
    simp only [OrderIso.addRight_apply]
    ring

theorem OMA.rotLift_apply (a t : ℝ) : (OMA.rotLift a).map t = t + a := by
  simp [OMA.rotLift]

theorem OMA.solution : type_of% @OMA.S_mo_356036.main := by
  intro n X _ _ _ _ _ _ c _ htors
  obtain ⟨m, b, hm, hb⟩ := htors
  have hm' : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hm)
  have key : ∀ (s : SingularSimplex X 2) (t : ℝ),
      (OMA.rotLift ((b (face 2 s) : ℝ) / m)).map
          ((OMA.rotLift ((b (face 0 s) : ℝ) / m)).map t) =
        (OMA.rotLift ((b (face 1 s) : ℝ) / m)).map t + (c s : ℝ) := by
    intro s t
    have h : (m : ℝ) * (c s : ℝ) =
        (b (face 0 s) : ℝ) - (b (face 1 s) : ℝ) + (b (face 2 s) : ℝ) := by
      have h0 := hb s
      unfold coboundaryOne at h0
      exact_mod_cast h0
    have hc : (c s : ℝ) =
        ((b (face 0 s) : ℝ) - (b (face 1 s) : ℝ) + (b (face 2 s) : ℝ)) / m := by
      rw [← h]
      field_simp
    simp only [OMA.rotLift_apply]
    rw [hc]
    ring
  refine ⟨{ transport := fun e => OMA.rotLift ((b e : ℝ) / m)
            triangle := fun s => ⟨c s, fun t => key s t⟩ }, ?_⟩
  refine ⟨fun _ => 0, fun s t => ?_⟩
  have h0 : coboundaryOne (fun _ : SingularSimplex X 1 => (0 : ℤ)) s = 0 := by
    simp [coboundaryOne]
  rw [h0, add_zero]
  exact key s t
