import OMAStatements.S_mo_182948

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f ⟨i, hi, hfi⟩ ⟨j, hj, hfj⟩
  by_contra h
  push Not at h
  have hconst : ∀ m ≤ n, f m = f 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [← h k (by omega)]
      exact ih (by omega)
  have h1 := hconst i hi
  have h2 := hconst j hj
  rw [hfi] at h1
  rw [hfj] at h2
  have : true = false := h1.trans h2.symm
  contradiction
