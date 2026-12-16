import OMAStatements.S_mse_2861089

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  have hramsey : ∀ m : ℕ, ∀ a b : ℕ, a + b = m → ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour false t) := by
    intro m
    induction m with
    | zero =>
      intro a b hab s hs
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      simp at hs
      obtain ⟨v, hv⟩ := hs
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
      intro x hx y hy hxy
      simp at hx hy
      exact absurd (hx.trans hy.symm) hxy
    | succ k ih =>
      intro a b hab s hs
      rcases a with _ | a
      · simp at hs
        obtain ⟨v, hv⟩ := hs
        left
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
        intro x hx y hy hxy
        simp at hx hy
        exact absurd (hx.trans hy.symm) hxy
      · rcases b with _ | b
        · simp at hs
          obtain ⟨v, hv⟩ := hs
          right
          refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
          intro x hx y hy hxy
          simp at hx hy
          exact absurd (hx.trans hy.symm) hxy
        · have hpos : 0 < s.card := by
            have hch : 0 < (a + 1 + (b + 1)).choose (a + 1) := Nat.choose_pos (by omega)
            omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          set s' := s.erase v
          set st := s'.filter (fun w => colour v w = true)
          set sf := s'.filter (fun w => colour v w = false)
          have hpart : st.card + sf.card = s'.card := by
            have hdisj : Disjoint st sf := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              simp only [st, sf, Finset.mem_filter] at hw1 hw2
              rw [hw1.2] at hw2
              exact Bool.noConfusion hw2.2
            have hunion : st ∪ sf = s' := by
              ext w
              simp only [st, sf, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro hw
                cases h : colour v w
                · right; exact ⟨hw, rfl⟩
                · left; exact ⟨hw, rfl⟩
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hs'card : s'.card = s.card - 1 := Finset.card_erase_of_mem hv
          have hpascal : (a + 1 + (b + 1)).choose (a + 1) =
              (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
            have h1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
            have h2 : a + (b + 1) = a + b + 1 := by omega
            have h3 : a + 1 + b = a + b + 1 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ]
          have hsplit : (a + (b + 1)).choose a ≤ st.card ∨ (a + 1 + b).choose (a + 1) ≤ sf.card := by
            omega
          rcases hsplit with hst | hsf
          · rcases ih a (b + 1) (by omega) st hst with ⟨t, ht_sub, ht_card, ht_mono⟩ | ⟨t, ht_sub, ht_card, ht_mono⟩
            · left
              have hv_not : v ∉ t := fun hvt => (Finset.mem_erase.mp (Finset.mem_filter.mp (ht_sub hvt)).1).1 rfl
              refine ⟨insert v t, ?_, ?_, ?_⟩
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxt
                · exact hv
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (ht_sub hxt)).1
              · rw [Finset.card_insert_of_notMem hv_not]; omega
              · intro x hx y hy hxy
                rcases Finset.mem_insert.mp hx with rfl | hxt <;>
                rcases Finset.mem_insert.mp hy with rfl | hyt
                · exact absurd rfl hxy
                · exact (Finset.mem_filter.mp (ht_sub hyt)).2
                · rw [hsym]; exact (Finset.mem_filter.mp (ht_sub hxt)).2
                · exact ht_mono x hxt y hyt hxy
            · right
              refine ⟨t, ?_, ht_card, ht_mono⟩
              intro x hx
              exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (ht_sub hx)).1
          · rcases ih (a + 1) b (by omega) sf hsf with ⟨t, ht_sub, ht_card, ht_mono⟩ | ⟨t, ht_sub, ht_card, ht_mono⟩
            · left
              refine ⟨t, ?_, ht_card, ht_mono⟩
              intro x hx
              exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (ht_sub hx)).1
            · right
              have hv_not : v ∉ t := fun hvt => (Finset.mem_erase.mp (Finset.mem_filter.mp (ht_sub hvt)).1).1 rfl
              refine ⟨insert v t, ?_, ?_, ?_⟩
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxt
                · exact hv
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (ht_sub hxt)).1
              · rw [Finset.card_insert_of_notMem hv_not]; omega
              · intro x hx y hy hxy
                rcases Finset.mem_insert.mp hx with rfl | hxt <;>
                rcases Finset.mem_insert.mp hy with rfl | hyt
                · exact absurd rfl hxy
                · exact (Finset.mem_filter.mp (ht_sub hyt)).2
                · rw [hsym]; exact (Finset.mem_filter.mp (ht_sub hxt)).2
                · exact ht_mono x hxt y hyt hxy
  refine ⟨fun a b s hs => hramsey (a + b) a b rfl s hs, ?_⟩
  intro n s hs
  have hch : (n + n).choose n ≤ 4 ^ n := by
    have hsum : (n + n).choose n ≤ ∑ k ∈ Finset.range (n + n + 1), (n + n).choose k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at hsum
    have h4 : 2 ^ (n + n) = 4 ^ n := by
      rw [show n + n = 2 * n by omega, pow_mul]; norm_num
    omega
  rcases hramsey (n + n) n n rfl s (hch.trans hs) with ⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩
  · exact ⟨true, t, h1, h2, h3⟩
  · exact ⟨false, t, h1, h2, h3⟩
