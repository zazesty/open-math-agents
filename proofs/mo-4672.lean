import OMAStatements.S_mo_4672

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hdeg
  have hsub : {x : ℝ | |p.eval x| = a} ⊆
      ({x : ℝ | (p - Polynomial.C a).eval x = 0} ∪ {x : ℝ | (p + Polynomial.C a).eval x = 0}) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rcases eq_or_eq_neg_of_abs_eq hx with h1 | h2
    · left; simp [h1]
    · right; simp [h2]
  have hp1 : p - Polynomial.C a ≠ 0 := by
    intro h0
    have hp : p = Polynomial.C a := sub_eq_zero.mp h0
    rw [hp] at hdeg
    simp at hdeg
  have hp2 : p + Polynomial.C a ≠ 0 := by
    intro h0
    have hp : p = -Polynomial.C a := eq_neg_of_add_eq_zero_left h0
    rw [hp] at hdeg
    simp at hdeg
  have hfin1 : {x : ℝ | (p - Polynomial.C a).eval x = 0}.Finite := by
    have : {x : ℝ | (p - Polynomial.C a).eval x = 0} = ((p - Polynomial.C a).roots.toFinset : Set ℝ) := by
      ext x
      simp [Polynomial.mem_roots hp1]
    rw [this]
    exact Finset.finite_toSet _
  have hfin2 : {x : ℝ | (p + Polynomial.C a).eval x = 0}.Finite := by
    have : {x : ℝ | (p + Polynomial.C a).eval x = 0} = ((p + Polynomial.C a).roots.toFinset : Set ℝ) := by
      ext x
      simp [Polynomial.mem_roots hp2]
    rw [this]
    exact Finset.finite_toSet _
  have hc1 : Set.ncard {x : ℝ | (p - Polynomial.C a).eval x = 0} ≤ p.natDegree := by
    have heq : {x : ℝ | (p - Polynomial.C a).eval x = 0} = ((p - Polynomial.C a).roots.toFinset : Set ℝ) := by
      ext x; simp [Polynomial.mem_roots hp1]
    rw [heq, Set.ncard_coe_finset]
    calc (p - Polynomial.C a).roots.toFinset.card
        ≤ (p - Polynomial.C a).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - Polynomial.C a).natDegree := Polynomial.card_roots' _
      _ ≤ max p.natDegree (Polynomial.C a).natDegree := Polynomial.natDegree_sub_le _ _
      _ = p.natDegree := by simp
  have hc2 : Set.ncard {x : ℝ | (p + Polynomial.C a).eval x = 0} ≤ p.natDegree := by
    have heq : {x : ℝ | (p + Polynomial.C a).eval x = 0} = ((p + Polynomial.C a).roots.toFinset : Set ℝ) := by
      ext x; simp [Polynomial.mem_roots hp2]
    rw [heq, Set.ncard_coe_finset]
    calc (p + Polynomial.C a).roots.toFinset.card
        ≤ (p + Polynomial.C a).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p + Polynomial.C a).natDegree := Polynomial.card_roots' _
      _ ≤ max p.natDegree (Polynomial.C a).natDegree := Polynomial.natDegree_add_le _ _
      _ = p.natDegree := by simp
  calc Set.ncard {x : ℝ | |p.eval x| = a}
      ≤ Set.ncard ({x : ℝ | (p - Polynomial.C a).eval x = 0} ∪ {x : ℝ | (p + Polynomial.C a).eval x = 0}) :=
        Set.ncard_le_ncard hsub (hfin1.union hfin2)
    _ ≤ Set.ncard {x : ℝ | (p - Polynomial.C a).eval x = 0} + Set.ncard {x : ℝ | (p + Polynomial.C a).eval x = 0} :=
        Set.ncard_union_le _ _
    _ ≤ p.natDegree + p.natDegree := add_le_add hc1 hc2
    _ = 2 * p.natDegree := by omega
