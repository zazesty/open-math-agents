import OMAStatements.S_mo_214871

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  constructor
  · intro x1 x2 y1 y2 hx hy
    by_cases h : (x1 + y1) ^ 2 + (x2 + y2) ^ 2 ≤ 2
    · left; exact h
    · right; nlinarith
  · intro m hm h
    rcases h with h | h <;> linarith
