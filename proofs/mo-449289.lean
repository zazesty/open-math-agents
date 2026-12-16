import OMAStatements.S_mo_449289

open OMA.S_mo_449289

theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hn7
    interval_cases n <;> decide
  · intro n hn1 hn8
    interval_cases n <;> decide
  · intro n hn1 hfn
    have hle : n ≤ 3 := by
      by_contra hgt
      push Not at hgt
      unfold f at hfn
      have : 24 ≤ n ^ 2 + n + 4 := by nlinarith
      omega
    interval_cases n <;> decide
