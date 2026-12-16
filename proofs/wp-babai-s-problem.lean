import OMAStatements.S_wp_babai_s_problem

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  intro S T hS hT sS sT f hf
  have hcard : S.card = T.card := by
    have hbij : (Finset.univ.filter fun y : Fin 5 => y - 0 ∈ S).card =
                (Finset.univ.filter fun y : Fin 5 => f y - f 0 ∈ T).card := by
      congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hf 0 y
    have h1 : (Finset.univ.filter fun y : Fin 5 => y - 0 ∈ S) = S := by
      ext y; simp
    have h2 : (Finset.univ.filter fun y : Fin 5 => f y - f 0 ∈ T).card = T.card := by
      refine Finset.card_bij (fun y _ => f y - f 0) ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; exact hy
      · intro y1 _ y2 _ h
        exact f.injective (sub_left_injective h)
      · intro z hz
        refine ⟨f.symm (z + f 0), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, add_sub_cancel_right]
          exact hz
        · simp
    rw [h1, h2] at hbij
    exact hbij
  have hfin : ∀ A B : Finset (Fin 5), 0 ∉ A → 0 ∉ B →
      OMA.S_wp_babai_s_problem.symmetric A → OMA.S_wp_babai_s_problem.symmetric B →
      A.card = B.card → ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ A ↔ u * x ∈ B := by
    decide
  exact hfin S T hS hT sS sT hcard
