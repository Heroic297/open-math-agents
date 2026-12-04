import OMAStatements.S_mo_81667

-- Problem: Sums of four squares and the modular invariant
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_81667.main := by
  exact fun n => Nat.sum_four_squares n
