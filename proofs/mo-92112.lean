import OMAStatements.S_mo_92112

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst hmul
  haveI : Fact p.Prime := ⟨hp⟩
  subst hst
  have h0 : s * (x - y) = 0 := by
    rw [mul_sub, hmul, sub_self]
  rcases mul_eq_zero.mp h0 with hs | hxy0
  · exact ⟨hs, hs⟩
  · exact absurd (sub_eq_zero.mp hxy0) hxy
