import OMAStatements.S_mo_451506

-- Problem: Complexity of continued fraction arithmetic operations
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_451506.main := by
  exact fun v => GenContFract.terminates_iff_rat v
