import OMAStatements.S_mo_160506

theorem OMA.solution : type_of% @OMA.S_mo_160506.main := by
  intro p _ n χ _ hne w
  constructor
  · intro h
    by_contra hw
    have hex : ∃ j : Fin n, w j ≠ j := by
      by_contra hall
      push Not at hall
      exact hw (Equiv.ext hall)
    rcases hex with ⟨j, hj⟩
    let i := w⁻¹ j
    have hij : i ≠ j := by
      intro heq
      apply hj
      have : w i = j := w.apply_symm_apply j
      rwa [heq] at this
    obtain ⟨x, hx⟩ := hne i j hij
    let t : Fin n → ℚ_[p]ˣ := Function.update 1 j x
    have ht := h t
    have hlhs : (∏ k, χ k (t (w k))) = χ i x := by
      rw [Finset.prod_eq_single i]
      · simp [t, i]
      · intro k _ hki
        have hwk : w k ≠ j := by
          intro hwk
          apply hki
          calc k = w⁻¹ (w k) := (w.symm_apply_apply k).symm
            _ = w⁻¹ j := by rw [hwk]
        simp [t, hwk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hrhs : (∏ k, χ k (t k)) = χ j x := by
      rw [Finset.prod_eq_single j]
      · simp [t]
      · intro k _ hkj
        simp [t, hkj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hlhs, hrhs] at ht
    apply hx
    rw [ht, mul_inv_cancel]
  · rintro rfl t
    rfl
