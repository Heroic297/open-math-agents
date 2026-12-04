import OMAStatements.S_mo_42696

-- Problem: Connection between Bernoulli polynomials and polygamma function
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_42696.main := by
  exact fun n x => Polynomial.bernoulli_eval_one_add n x
