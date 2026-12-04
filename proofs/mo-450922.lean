import OMAStatements.S_mo_450922

-- Problem: Representations of $\mathrm{sl}(3,\mathbb{C})$ and Catalan-like paths
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_450922.main := by
  exact fun n => catalan_eq_centralBinom_div n
