import OMAStatements.S_mo_397320

-- Problem: Finite trees with forests realizing all partitions
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  exact fun V [Fintype V] G [Fintype ↑G.edgeSet] a => SimpleGraph.IsTree.card_edgeFinset a
