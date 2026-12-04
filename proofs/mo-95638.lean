import OMAStatements.S_mo_95638

-- Problem: analog for the discriminant of number fields in the function field case?
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_95638.main := by
  exact fun K [Field K] [NumberField K] a => NumberField.abs_discr_gt_two a
