import OMAStatements.S_mo_159296

-- Problem: square-free parts of values of polynomials
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_159296.main := by
  exact fun n => Nat.sq_mul_squarefree n
