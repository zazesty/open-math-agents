import OMAStatements.S_mo_147042

theorem OMA.solution : type_of% @OMA.S_mo_147042.main := by
  intro s n
  have h := Finset.sum_pow_eq_sum_piAntidiag (s := (Finset.univ : Finset (Fin s))) (f := fun _ => (1 : ℕ)) n
  simpa using h.symm
