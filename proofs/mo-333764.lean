import OMAStatements.S_mo_333764

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨9 * X ^ 4, -9 * X ^ 4 + 3 * X, -9 * X ^ 3 + 1, ?_, ?_⟩
    · have hd : (9 * X ^ 4 : ℤ[X]).natDegree = 4 := by compute_degree!
      omega
    · norm_num; ring
  · refine ⟨6 * X ^ 3 + 1, -6 * X ^ 3 + 1, -6 * X ^ 2, ?_, ?_⟩
    · have hd : (6 * X ^ 3 + 1 : ℤ[X]).natDegree = 3 := by compute_degree!
      omega
    · norm_num; ring
