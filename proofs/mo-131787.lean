import OMAStatements.S_mo_131787

open OMA.S_mo_131787

private lemma lcaStep_idemp {α : Type} [DecidableEq α] [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) :
    lcaStep (lcaStep S) = lcaStep S := by
  apply Finset.Subset.antisymm
  · intro z hz
    rw [lcaStep] at hz
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hz
    rcases hz with hz | ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    · exact hz
    · simp only [lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      have hpair : ∀ w ∈ lcaStep S, ∃ a ∈ S, ∃ b ∈ S, w = a ⊓ b := by
        intro w hw
        simp only [lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hw
        rcases hw with hw | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        · exact ⟨w, hw, w, hw, (inf_idem w).symm⟩
        · exact ⟨a, ha, b, hb, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hpair u hu
      obtain ⟨c, hc, d, hd, rfl⟩ := hpair v hv
      have h3 : ∀ x y w : α, (x ⊓ y) ⊓ w = x ⊓ y ∨ (x ⊓ y) ⊓ w = x ⊓ w := by
        intro x y w
        have hcomp := (hchain x).total (show x ⊓ y ∈ Set.Iic x from inf_le_left)
          (show x ⊓ w ∈ Set.Iic x from inf_le_left)
        rcases hcomp with hle | hle
        · left; exact le_antisymm inf_le_left (le_inf le_rfl (le_trans hle inf_le_right))
        · right
          exact le_antisymm (le_inf (le_trans inf_le_left inf_le_left) inf_le_right)
            (le_inf (le_inf inf_le_left (le_trans hle inf_le_right)) inf_le_right)
      rcases h3 a b (c ⊓ d) with h1 | h1
      · rw [h1]; exact Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      · rw [h1, inf_comm a (c ⊓ d)]
        rcases h3 c d a with h2 | h2
        · rw [h2]; exact Or.inr ⟨(c, d), ⟨hc, hd⟩, rfl⟩
        · rw [h2]; exact Or.inr ⟨(c, a), ⟨hc, ha⟩, rfl⟩
  · intro z hz; exact Finset.mem_union_left _ hz

private lemma lcaStep_iter_sub {α : Type} [DecidableEq α] [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) (m : ℕ) :
    lcaStep^[m] S ⊆ lcaStep S := by
  induction m with
  | zero => exact fun z hz => Finset.mem_union_left _ hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmono : ∀ A B : Finset α, A ⊆ B → lcaStep A ⊆ lcaStep B := by
      intro A B hAB z hz
      simp only [lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hz ⊢
      rcases hz with hz | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      · exact Or.inl (hAB hz)
      · exact Or.inr ⟨(a, b), ⟨hAB ha, hAB hb⟩, rfl⟩
    have h1 := hmono _ _ ih
    rwa [lcaStep_idemp hchain S] at h1

private lemma exists_max_of_chain {α : Type} [DecidableEq α] [PartialOrder α]
    (K : Finset α) (hK : K.Nonempty) (hK_chain : IsChain (· ≤ ·) (K : Set α)) :
    ∃ m₀ ∈ K, ∀ m ∈ K, m ≤ m₀ := by
  induction K using Finset.induction_on with
  | empty => exact absurd hK Finset.not_nonempty_empty
  | @insert a U haU ihU =>
    by_cases hU : U.Nonempty
    · obtain ⟨u₀, hu₀, hmaxU⟩ := ihU hU (hK_chain.mono (by simp))
      rcases hK_chain.total (show a ∈ (insert a U : Finset α) by simp) (show u₀ ∈ (insert a U : Finset α) by simp [hu₀]) with hle | hle
      · refine ⟨u₀, Finset.mem_insert_of_mem hu₀, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hmU
        · exact hle
        · exact hmaxU m hmU
      · refine ⟨a, Finset.mem_insert_self a U, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hmU
        · exact le_rfl
        · exact le_trans (hmaxU m hmU) hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      exact ⟨a, Finset.mem_singleton_self a, fun m hm => by rw [Finset.mem_singleton.mp hm]⟩

private lemma lcaStep_card_le {α : Type} [DecidableEq α] [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) (hS : S.Nonempty) :
    (lcaStep S).card ≤ 2 * S.card - 1 := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert x T hxT ih =>
    by_cases hT : T.Nonempty
    · have ihT := ih hT
      let M := T.image (fun y => x ⊓ y)
      have hM_ne : M.Nonempty := hT.image _
      have hM_chain : IsChain (· ≤ ·) (M : Set α) :=
        (hchain x).mono (fun z hz => by
          rw [Finset.mem_coe, Finset.mem_image] at hz
          obtain ⟨y, _, rfl⟩ := hz
          exact inf_le_left)
      obtain ⟨m₀, hm₀M, hmax⟩ := exists_max_of_chain M hM_ne hM_chain
      rw [Finset.mem_image] at hm₀M
      obtain ⟨y₀, hy₀T, rfl⟩ := hm₀M
      have hsub : lcaStep (insert x T) ⊆ insert x (insert (x ⊓ y₀) (lcaStep T)) := by
        intro z hz
        simp only [lcaStep, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_insert] at hz ⊢
        rcases hz with (rfl | hzT) | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hzT))
        · dsimp only at ha hb ⊢
          rcases ha with ha | haT <;> rcases hb with hb | hbT
          · rw [ha, hb, inf_idem]; exact Or.inl rfl
          · rw [ha]; have hle : x ⊓ b ≤ x ⊓ y₀ := hmax (x ⊓ b) (Finset.mem_image.mpr ⟨b, hbT, rfl⟩)
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact Or.inr (Or.inl heq)
            · right; right; right
              refine ⟨(b, y₀), ⟨hbT, hy₀T⟩, ?_⟩
              have h1 : x ⊓ b ≤ b ⊓ y₀ := le_inf inf_le_right (le_trans hle inf_le_right)
              have hcomp := (hchain y₀).total (show b ⊓ y₀ ∈ Set.Iic y₀ from inf_le_right)
                (show x ⊓ y₀ ∈ Set.Iic y₀ from inf_le_right)
              rcases hcomp with hle2 | hle2
              · exact le_antisymm (le_inf (le_trans hle2 inf_le_left) inf_le_left) h1
              · exfalso
                exact not_lt_of_ge (le_inf inf_le_left (le_trans hle2 inf_le_left)) hlt
          · rw [hb, inf_comm]
            have hle : x ⊓ a ≤ x ⊓ y₀ := hmax (x ⊓ a) (Finset.mem_image.mpr ⟨a, haT, rfl⟩)
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact Or.inr (Or.inl heq)
            · right; right; right
              refine ⟨(a, y₀), ⟨haT, hy₀T⟩, ?_⟩
              have h1 : x ⊓ a ≤ a ⊓ y₀ := le_inf inf_le_right (le_trans hle inf_le_right)
              have hcomp := (hchain y₀).total (show a ⊓ y₀ ∈ Set.Iic y₀ from inf_le_right)
                (show x ⊓ y₀ ∈ Set.Iic y₀ from inf_le_right)
              rcases hcomp with hle2 | hle2
              · exact le_antisymm (le_inf (le_trans hle2 inf_le_left) inf_le_left) h1
              · exfalso
                exact not_lt_of_ge (le_inf inf_le_left (le_trans hle2 inf_le_left)) hlt
          · exact Or.inr (Or.inr (Or.inr ⟨(a, b), ⟨haT, hbT⟩, rfl⟩))
      have hcard1 := Finset.card_le_card hsub
      have hcard2 : (insert x (insert (x ⊓ y₀) (lcaStep T))).card ≤ (lcaStep T).card + 2 :=
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      rw [Finset.card_insert_of_notMem hxT]
      have hTpos : 1 ≤ T.card := hT.card_pos
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      have h1 : lcaStep ({x} : Finset α) = {x} := by ext z; simp [lcaStep]
      change (lcaStep {x}).card ≤ 2 * ({x} : Finset α).card - 1
      rw [h1]; simp

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ hchain S hS m
  exact le_trans (Finset.card_le_card (lcaStep_iter_sub hchain S m)) (lcaStep_card_le hchain S hS)
