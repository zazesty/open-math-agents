import OMAStatements.S_mo_435725

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V _ D hD p hp U u v hgap σ hσ
  have hsum_p : ∑ x : V, (p x + p (σ x)) = 2 * ∑ x : V, p x := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ p]
    ring
  have hbound : ∀ w : V, D w (σ w) - p w - p (σ w) ≤ (∑ x : V, D x (σ x)) - 2 * ∑ x : V, p x := by
    intro w
    have hdiff : (∑ x : V, D x (σ x)) - 2 * ∑ x : V, p x = ∑ x : V, (D x (σ x) - p x - p (σ x)) := by
      rw [← hsum_p, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hdiff]
    exact Finset.single_le_sum (f := fun x => D x (σ x) - p x - p (σ x))
      (fun x _ => by linarith [hp x (σ x)]) (Finset.mem_univ w)
  constructor
  · intro huv
    have h1 := hbound u
    rw [huv] at h1
    linarith
  · intro hvu
    have h1 := hbound v
    rw [hvu, hD v u] at h1
    linarith
