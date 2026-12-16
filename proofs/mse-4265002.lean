import OMAStatements.S_mse_4265002

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h1 h2 h3
  constructor
  · have h4 : q ^ (k + 1) = q * q ^ k := by rw [pow_succ, mul_comm]
    linear_combination q * h2 - (q - 1) * h1 + i * h3 - i * h4
  · field_simp [hi]
    linear_combination -i * h1 - 2 * h2
