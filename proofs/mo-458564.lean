import OMAStatements.S_mo_458564

theorem OMA.solution : type_of% @OMA.S_mo_458564.main := by
  intro R _ _ I
  obtain ⟨J, hIJ⟩ := exists_isCompl (I : Submodule R R)
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp h1 with ⟨e, he, f, hf, hef⟩
  refine ⟨e, ?_, ?_⟩
  · have hmem : e - e * e ∈ I ⊓ J := by
      refine ⟨I.sub_mem he (I.mul_mem_left e he), ?_⟩
      have heq : e - e * e = e * f := by
        calc
          e - e * e = e * 1 - e * e := by rw [mul_one]
          _ = e * (e + f) - e * e := by rw [← hef]
          _ = e * f := by rw [mul_add]; abel
      rw [heq]
      exact J.mul_mem_left e hf
    rw [hIJ.inf_eq_bot, Submodule.mem_bot] at hmem
    exact (sub_eq_zero.mp hmem).symm
  · apply le_antisymm
    · intro x hx
      have hmem : x - x * e ∈ I ⊓ J := by
        refine ⟨I.sub_mem hx (I.mul_mem_left x he), ?_⟩
        have heq : x - x * e = x * f := by
          calc
            x - x * e = x * 1 - x * e := by rw [mul_one]
            _ = x * (e + f) - x * e := by rw [← hef]
            _ = x * f := by rw [mul_add]; abel
        rw [heq]
        exact J.mul_mem_left x hf
      rw [hIJ.inf_eq_bot, Submodule.mem_bot] at hmem
      have hxe : x = x * e := sub_eq_zero.mp hmem
      rw [hxe]
      exact Ideal.mul_mem_left _ x (Ideal.subset_span (Set.mem_singleton e))
    · rw [Ideal.span_singleton_le_iff_mem]
      exact he
