import OMAStatements.S_mo_476684

-- Problem: Stone–Weierstrass theorem for topological fields
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_476684.main := by
  exact fun a b => polynomialFunctions_closure_eq_top a b
