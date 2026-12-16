import OMAStatements.S_mo_320639

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  constructor
  · intro x1 x2 x3 y h1 h2 h3
    have h12 : x1 ^ 2 = x2 ^ 2 := by linarith
    have h13 : x1 ^ 2 = x3 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h12 with rfl | h12n
    · left; rfl
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h13 with rfl | h13n
      · right; left; rfl
      · right; right; linarith
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
