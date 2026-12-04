import OMAStatements.S_mo_53952

-- Problem: Maximal ideals in polynomial rings over algebraically closed fields - when Weak Nullstellensatz does not apply
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_53952.main := by
  exact fun K [Field K] [IsAlgClosed K] n I => MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton
