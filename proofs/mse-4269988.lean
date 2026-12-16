import OMAStatements.S_mse_4269988

theorem OMA.solution : type_of% @OMA.S_mse_4269988.main := by
  constructor
  · intro m t r h1 h2
    rcases le_total ((2 : ℤ)^r) t with hle | hle
    · rw [min_eq_left hle] at h1
      rw [max_eq_right hle] at h2
      rw [abs_of_nonpos (by omega)]
      omega
    · rw [min_eq_right hle] at h1
      rw [max_eq_left hle] at h2
      rw [abs_of_nonneg (by omega)]
      omega
  · refine ⟨5, 1, 7, 2, 11, ?_⟩
    decide
