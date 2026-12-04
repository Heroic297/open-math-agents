import OMAStatements.S_mo_418802

-- Problem: Surreal numbers and the ultrafilter lemma
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_418802.main := by
  exact fun α F a => Ultrafilter.exists_le F
