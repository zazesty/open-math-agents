import OMAStatements.S_mse_2271294

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  have hcost_app : ∀ (f s : V) (l1 l2 : List V) (m : V),
      OMA.S_mse_2271294.cost D f s (l1 ++ m :: l2) =
      OMA.S_mse_2271294.cost D m s l1 + OMA.S_mse_2271294.cost D f m l2 := by
    intro f s l1
    induction l1 generalizing s with
    | nil =>
      intro l2 m
      simp [OMA.S_mse_2271294.cost]
    | cons x l1 ih =>
      intro l2 m
      simp [OMA.S_mse_2271294.cost, ih, add_assoc]
  have hcost_rev : ∀ (l : List V) (a b : V),
      OMA.S_mse_2271294.cost D b a l.reverse = OMA.S_mse_2271294.cost D a b l := by
    intro l
    induction l with
    | nil =>
      intro a b
      simp [OMA.S_mse_2271294.cost, hs a b]
    | cons x l ih =>
      intro a b
      rw [List.reverse_cons, hcost_app, ih a x]
      simp [OMA.S_mse_2271294.cost, hs b x, add_comm]
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
  have hv' : v ∈ a ∨ v ∈ b := by
    simp only [List.mem_append, List.mem_cons] at hv
    rcases hv with h | rfl | h
    · left; exact h
    · exact absurd rfl hne.symm
    · right; exact h
  rcases hv' with hva | hvb
  · obtain ⟨c, d, rfl⟩ := List.append_of_mem hva
    refine ⟨((c ++ v :: d) ++ u :: b).reverse, List.reverse_perm _, ?_, hcost_rev _ depot depot⟩
    refine ⟨b.reverse, d.reverse, c.reverse, ?_⟩
    simp [List.append_assoc]
  · obtain ⟨c, d, rfl⟩ := List.append_of_mem hvb
    exact ⟨a ++ u :: (c ++ v :: d), List.Perm.refl _, ⟨a, c, d, rfl⟩, rfl⟩
