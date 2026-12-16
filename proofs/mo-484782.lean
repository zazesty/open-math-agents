import OMAStatements.S_mo_484782

theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  intro n g
  have hne_last : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    exact Nat.ne_of_lt i.isLt this
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hsw : Equiv.swap i.castSucc (Fin.last n) = Equiv.swap j.castSucc (Fin.last n) :=
      mul_right_cancel hij
    have hev := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) hsw
    simp only [Equiv.swap_apply_right] at hev
    exact Fin.castSucc_injective n hev
  · intro i
    constructor
    · intro h
      unfold OMA.S_mo_484782.neighbor at h
      have hsw : Equiv.swap i.castSucc (Fin.last n) = 1 :=
        mul_right_cancel (h.trans (one_mul g).symm)
      have hev := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) hsw
      simp only [Equiv.swap_apply_right, Equiv.Perm.one_apply] at hev
      exact hne_last i hev
    · unfold OMA.S_mo_484782.neighbor
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  · unfold OMA.S_mo_484782.lap OMA.S_mo_484782.parity OMA.S_mo_484782.neighbor
    have hterm : ∀ i : Fin n,
        (Equiv.Perm.sign g : ℤ) - (Equiv.Perm.sign (Equiv.swap i.castSucc (Fin.last n) * g) : ℤ) =
        2 * (Equiv.Perm.sign g : ℤ) := by
      intro i
      rw [map_mul, Equiv.Perm.sign_swap (hne_last i)]
      simp only [Units.val_neg, neg_one_mul]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
