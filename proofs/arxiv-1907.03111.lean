import OMAStatements.S_arxiv_1907_03111

open Cardinal Set
open scoped Cardinal
open OMA.S_arxiv_1907_03111

universe u

private lemma card_toType_eq (o : Ordinal.{u}) : #(o.ToType) = o.card := by
  rw [← Ordinal.card_type ((· < ·) : o.ToType → o.ToType → Prop), Ordinal.type_toType]

private lemma card_idx (c : Cardinal.{u}) : #(Idx c) = c := by
  rw [Idx, card_toType_eq, Cardinal.card_ord]

private lemma card_Iio_lt {c : Cardinal.{u}} (b : Idx c) :
    #({a : Idx c | a < b}) < c := by
  set o : Ordinal.{u} := Ordinal.typein ((· < ·) : Idx c → Idx c → Prop) b
  have hlt : o < c.ord := by
    have := Ordinal.typein_lt_type ((· < ·) : Idx c → Idx c → Prop) b
    rwa [Ordinal.type_toType] at this
  let f : {a : Idx c | a < b} → o.ToType := fun a =>
    Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop)
      ⟨Ordinal.typein ((· < ·) : Idx c → Idx c → Prop) a.1, by
        rw [Ordinal.type_toType]
        exact (Ordinal.typein_lt_typein ((· < ·) : Idx c → Idx c → Prop)).mpr a.2⟩
  have hf : Function.Injective f := by
    intro a₁ a₂ h
    have h1 := (Ordinal.enum ((· < ·) : o.ToType → o.ToType → Prop)).injective h
    have h2 := congr_arg Subtype.val h1
    exact Subtype.ext ((Ordinal.typein ((· < ·) : Idx c → Idx c → Prop)).injective h2)
  have hle : #({a : Idx c | a < b}) ≤ o.card := by
    rw [← card_toType_eq o]
    exact Cardinal.mk_le_of_injective hf
  exact lt_of_le_of_lt hle (Cardinal.lt_ord.mp hlt)

private lemma exists_ge_of_card_eq {lam : Cardinal.{u}} (S : Set (Idx lam))
    (hS : #S = lam) (b : Idx lam) : ∃ a ∈ S, b ≤ a := by
  by_contra h
  push Not at h
  have hsub : S ⊆ {a : Idx lam | a < b} := fun a ha => h a ha
  have hle : #S ≤ #({a : Idx lam | a < b}) := Cardinal.mk_le_mk_of_subset hsub
  rw [hS] at hle
  exact not_lt_of_ge hle (card_Iio_lt b)

private lemma exists_gt_idx {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (y : Idx κ) :
    ∃ z : Idx κ, y < z := by
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set (Idx κ)) = insert y {a : Idx κ | a < y} := by
    ext a; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_setOf_eq, true_iff]
    exact (lt_or_eq_of_le (h a)).symm
  have hcard : #(Idx κ) = #((insert y {a : Idx κ | a < y} : Set (Idx κ))) := by
    rw [← Cardinal.mk_univ, huniv]
  rw [card_idx] at hcard
  have hlt : #((insert y {a : Idx κ | a < y} : Set (Idx κ))) < κ := by
    have h1 : #((insert y {a : Idx κ | a < y} : Set (Idx κ))) ≤ #({a : Idx κ | a < y}) + 1 :=
      Cardinal.mk_insert_le
    exact lt_of_le_of_lt h1 (Cardinal.add_lt_of_lt hκ (card_Iio_lt y)
      (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ))
  exact (ne_of_lt hlt) hcard.symm

private lemma dominatingNumber_mono {κ lam : Cardinal.{u}}
    {r₁ r₂ : Maps κ lam → Maps κ lam → Prop}
    (hrefl : ∀ f, r₁ f f)
    (himp : ∀ f g, r₁ f g → r₂ f g) :
    dominatingNumber r₂ ≤ dominatingNumber r₁ := by
  apply csInf_le_csInf
  · exact OrderBot.bddBelow _
  · exact ⟨#(Set.univ : Set (Maps κ lam)), Set.univ, rfl, fun f => ⟨f, trivial, hrefl f⟩⟩
  · rintro c ⟨F, rfl, hF⟩
    exact ⟨F, rfl, fun f => let ⟨g, hg, hr⟩ := hF f; ⟨g, hg, himp f g hr⟩⟩

private lemma lam_le_card_of_tailLE {κ lam : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκlam : κ ≤ lam)
    (F : Set (Maps κ lam)) (hF : ∀ f, ∃ g ∈ F, tailLE f g) :
    lam ≤ #F := by
  have hlam_inf : ℵ₀ ≤ lam := le_trans hκ hκlam
  have hκ_pos : 0 < κ := lt_of_lt_of_le Cardinal.aleph0_pos hκ
  have hκ_ne : Nonempty (Idx κ) := by
    rw [← Cardinal.mk_ne_zero_iff, card_idx]; exact hκ_pos.ne'
  have hF_ne : Nonempty F := by
    obtain ⟨g, hg, _⟩ := hF (fun _ => Classical.arbitrary (Idx κ))
    exact ⟨⟨g, hg⟩⟩
  by_contra hlt
  push Not at hlt
  have hprod : #(F × Idx lam) = #(Idx lam) := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, card_idx]
    exact Cardinal.mul_eq_right hlam_inf hlt.le (Cardinal.mk_ne_zero _)
  obtain ⟨e⟩ := Cardinal.eq.mp hprod.symm
  let f : Maps κ lam := fun a => Classical.choose (exists_gt_idx hκ ((e a).1.1 a))
  obtain ⟨g, hg, b, hb⟩ := hF f
  let S : Set (Idx lam) := {a : Idx lam | (e a).1 = ⟨g, hg⟩}
  have hS : #S = lam := by
    have hbij : Nonempty (Idx lam ≃ S) := ⟨{
      toFun := fun x => ⟨e.symm (⟨g, hg⟩, x), by simp [S]⟩
      invFun := fun a => (e a.1).2
      left_inv := fun x => by simp
      right_inv := fun a => by
        ext
        have ha : (e a.1).1 = ⟨g, hg⟩ := a.2
        have hpair : (⟨g, hg⟩, (e a.1).2) = e a.1 := Prod.ext ha.symm rfl
        dsimp only; rw [hpair, e.symm_apply_apply]
    }⟩
    rw [← Cardinal.eq.mpr hbij, card_idx]
  obtain ⟨a, haS, hba⟩ := exists_ge_of_card_eq S hS b
  have hle : f a ≤ g a := hb a hba
  have hgt : g a < f a := by
    have h1 := Classical.choose_spec (exists_gt_idx hκ ((e a).1.1 a))
    have ha' : (e a).1 = ⟨g, hg⟩ := haS
    simpa [f, ha'] using h1
  exact not_lt_of_ge hle hgt

private lemma dominatingNumber_le_tailLE {κ lam : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκlam : κ ≤ lam) :
    dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) ≤
      dominatingNumber (tailLE (κ := κ) (lam := lam)) := by
  have hlam_inf : ℵ₀ ≤ lam := le_trans hκ hκlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le Cardinal.aleph0_pos hlam_inf
  have hlam_ne : Nonempty (Idx lam) := by
    rw [← Cardinal.mk_ne_zero_iff, card_idx]; exact hlam_pos.ne'
  have hne : {c | ∃ F : Set (Maps κ lam), #F = c ∧ ∀ f, ∃ g ∈ F, tailLE f g}.Nonempty := by
    refine ⟨#(Set.univ : Set (Maps κ lam)), Set.univ, rfl, fun f =>
      ⟨f, trivial, Classical.arbitrary (Idx lam), fun _ _ => le_rfl⟩⟩
  have hmem := csInf_mem hne
  obtain ⟨F, hFcard, hF⟩ := hmem
  have hlam_le : lam ≤ #F := lam_le_card_of_tailLE hκ hκlam F hF
  have hF_inf : ℵ₀ ≤ #F := le_trans hlam_inf hlam_le
  have hprod : #(Idx lam × Idx lam) = #(Idx lam) := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, card_idx]
    exact Cardinal.mul_eq_self hlam_inf
  obtain ⟨e⟩ := Cardinal.eq.mp hprod.symm
  have hfib : ∀ x : Idx lam, #({c : Idx lam | (e c).1 = x}) = lam := by
    intro x
    have hbij : Nonempty (Idx lam ≃ {c : Idx lam | (e c).1 = x}) := ⟨{
      toFun := fun y => ⟨e.symm (x, y), by simp⟩
      invFun := fun c => (e c.1).2
      left_inv := fun y => by simp
      right_inv := fun c => by
        ext
        have hc : (e c.1).1 = x := c.2
        have hpair : (x, (e c.1).2) = e c.1 := Prod.ext hc.symm rfl
        dsimp only; rw [hpair, e.symm_apply_apply]
    }⟩
    rw [← Cardinal.eq.mpr hbij, card_idx]
  let pick : Idx lam → Idx lam → Idx lam := fun x b =>
    Classical.choose (exists_ge_of_card_eq {c : Idx lam | (e c).1 = x} (hfib x) b)
  have hpick_spec : ∀ x b, (e (pick x b)).1 = x ∧ b ≤ pick x b := fun x b =>
    Classical.choose_spec (exists_ge_of_card_eq {c : Idx lam | (e c).1 = x} (hfib x) b)
  let φ : F × Idx lam → Maps κ lam := fun p x => p.1.1 (pick x p.2)
  let F' : Set (Maps κ lam) := Set.range φ
  have hF'_dom : ∀ f : Maps κ lam, ∃ g' ∈ F', f ≤ g' := by
    intro f
    obtain ⟨g, hg, b, hb⟩ := hF (fun c => f (e c).1)
    refine ⟨φ (⟨g, hg⟩, b), ⟨(⟨g, hg⟩, b), rfl⟩, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := hpick_spec x b
    have hle := hb (pick x b) h2
    dsimp only at hle
    rwa [h1] at hle
  have hF'_card : #F' ≤ #F := by
    calc #F' ≤ #(F × Idx lam) := Cardinal.mk_range_le
      _ = #F * lam := by simp only [Cardinal.mk_prod, Cardinal.lift_id, card_idx]
      _ = #F := Cardinal.mul_eq_left hF_inf hlam_le hlam_pos.ne'
  calc dominatingNumber (κ := κ) (lam := lam) (· ≤ ·)
      ≤ #F' := csInf_le (OrderBot.bddBelow _) ⟨F', rfl, hF'_dom⟩
    _ ≤ #F := hF'_card
    _ = dominatingNumber (tailLE (κ := κ) (lam := lam)) := hFcard

private lemma smallLE_imp_tailLE {κ lam : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hκlam : κ ≤ lam) (hκcof : κ ≤ lam.ord.cof)
    {f g : Maps κ lam} (h : smallLE f g) :
    tailLE f g := by
  let S : Set (Idx lam) := {a | g a < f a}
  have hS_lt : #S < lam.ord.cof := lt_of_lt_of_le h hκcof
  let t : S → Ordinal.{u} := fun a => Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) a.1
  have ht_lt : ∀ a : S, t a < lam.ord := fun a => by
    have := Ordinal.typein_lt_type ((· < ·) : Idx lam → Idx lam → Prop) a.1
    rwa [Ordinal.type_toType] at this
  have hsup_lt : (⨆ a : S, t a) < lam.ord := by
    apply Ordinal.iSup_lt_ord_lift
    · simpa using hS_lt
    · exact ht_lt
  let b0 : Idx lam := Ordinal.enum ((· < ·) : Idx lam → Idx lam → Prop)
    ⟨⨆ a : S, t a, by rwa [Ordinal.type_toType]⟩
  obtain ⟨b, hb⟩ := exists_gt_idx (le_trans hκ hκlam) b0
  refine ⟨b, fun a ha => ?_⟩
  by_contra hlt
  push Not at hlt
  have hle_ord : t ⟨a, hlt⟩ ≤ ⨆ x : S, t x := le_ciSup (f := t) (Ordinal.bddAbove_range t) ⟨a, hlt⟩
  have hle_b0 : a ≤ b0 := by
    by_contra hgt
    push Not at hgt
    have hlt_ord : Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) b0 <
        Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) a :=
      (Ordinal.typein_lt_typein ((· < ·) : Idx lam → Idx lam → Prop)).mpr hgt
    have htb0 : Ordinal.typein ((· < ·) : Idx lam → Idx lam → Prop) b0 = ⨆ x : S, t x :=
      Ordinal.typein_enum ((· < ·) : Idx lam → Idx lam → Prop) _
    rw [htb0] at hlt_ord
    exact not_lt_of_ge hle_ord hlt_ord
  exact not_lt_of_ge ha (lt_of_le_of_lt hle_b0 hb)

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03111.main := by
  intro κ lam hκreg hκlam
  have hκ : ℵ₀ ≤ κ := hκreg.aleph0_le
  have hlam_pos : 0 < lam := lt_of_lt_of_le Cardinal.aleph0_pos (le_trans hκ hκlam)
  have hlam_ne : Nonempty (Idx lam) := by
    rw [← Cardinal.mk_ne_zero_iff, card_idx]; exact hlam_pos.ne'
  have h1 : dominatingNumber (κ := κ) (lam := lam) (· ≤ ·) =
      dominatingNumber (tailLE (κ := κ) (lam := lam)) := by
    apply le_antisymm
    · exact dominatingNumber_le_tailLE hκ hκlam
    · exact dominatingNumber_mono (fun _ => le_rfl)
        (fun f g hfg => ⟨Classical.arbitrary (Idx lam), fun a _ => hfg a⟩)
  refine ⟨h1, fun hκcof => ?_⟩
  apply le_antisymm
  · rw [← h1]
    exact dominatingNumber_mono (fun _ => le_rfl) (fun f g hfg => by
      have hempty : {a : Idx lam | g a < f a} = ∅ := by
        ext a; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hfg a
      rw [smallLE, hempty]; simp only [Cardinal.mk_eq_zero]
      exact lt_of_lt_of_le Cardinal.aleph0_pos hκ)
  · exact dominatingNumber_mono (fun f => by
      have hempty : {a : Idx lam | f a < f a} = ∅ := by ext a; simp
      rw [smallLE, hempty]; simp only [Cardinal.mk_eq_zero]
      exact lt_of_lt_of_le Cardinal.aleph0_pos hκ)
      (fun f g h => smallLE_imp_tailLE hκ hκlam hκcof h)
