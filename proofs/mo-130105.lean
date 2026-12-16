import OMAStatements.S_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y ⟨j, hj, hother⟩
  have hdiff : (∑ i : Fin n, x i) - (∑ i : Fin n, y i) = x j - y j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single j ?_ ?_
    · intro i _ hij
      rw [hother i hij, sub_self]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rcases hj with h | h <;> omega
