import OMAStatements.S_mo_149397

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t hle
  by_contra h
  push_neg at h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsum : ∑ i : Fin n, X i < ∑ _ : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : (∑ i : Fin n, X i) / (n : ℝ) < t := (div_lt_iff₀ hn_pos).mpr (by linarith)
  linarith
