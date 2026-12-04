import OMAStatements.S_mo_421132

-- Problem: A question regarding the Hahn-Banach theorem and Banach limits
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_421132.main := by
  exact fun E [NormedAddCommGroup E] [NormedSpace ℝ E] p f => exists_extension_norm_eq p f
