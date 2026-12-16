import OMAStatements.S_mo_431405

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b ha hb
    rw [one_pow, zero_pow (by omega), sub_zero]
  · intro a b ha hb hodd
    rw [zero_pow (by omega), hodd.neg_one_pow]
    norm_num
