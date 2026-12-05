import OMAStatements.S_mo_194567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  obtain ⟨_, hreg, hadj, _⟩ := h
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.card_neighborSet_eq_degree]
    exact hreg v
  · intro w
    have hvw : G.Adj v w.1 := w.2
    have key : Fintype.card (G.commonNeighbors v w.1) = 8 := hadj v w.1 hvw
    have hcn : ∀ y : G.commonNeighbors v w.1, G.Adj v y.1 ∧ G.Adj w.1 y.1 :=
      fun y => y.2
    have hmem : ∀ x : V, G.Adj v x → G.Adj w.1 x → x ∈ G.commonNeighbors v w.1 := by
      intro x h1 h2
      have h3 : G.Adj v x ∧ G.Adj w.1 x := ⟨h1, h2⟩
      exact h3
    have e : ((G.induce (G.neighborSet v)).neighborSet w) ≃ G.commonNeighbors v w.1 :=
      { toFun := fun x => ⟨x.1.1, hmem x.1.1 x.1.2 x.2⟩
        invFun := fun y => ⟨⟨y.1, (hcn y).1⟩, (hcn y).2⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl }
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    exact (Fintype.card_congr e).trans key
