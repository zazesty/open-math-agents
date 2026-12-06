import OMAStatements.S_arxiv_1904_08346

open scoped BigOperators
open OMA.S_arxiv_1904_08346

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  have hrel : ∀ i : Fin n,
      generator i ^ 2 = -2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j := by
    intro i
    have hmem : MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
        ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j ∈ relations n :=
      Ideal.subset_span ⟨i, rfl⟩
    have hq : Ideal.Quotient.mk (relations n) (MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
        ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp only [map_add, map_mul, map_pow, map_ofNat, map_sum] at hq
    change generator i ^ 2 + 2 * generator i *
      ∑ j ∈ Finset.univ.filter (· < i), generator j = 0 at hq
    calc generator i ^ 2
        = -(2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j) :=
            eq_neg_of_add_eq_zero_left hq
      _ = -2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j := by ring
  let Sk (k : ℕ) : Submodule ℂ (DotLine n) :=
    Submodule.span ℂ {x | ∃ s : Finset (Fin n), (∀ i ∈ s, i.val < k) ∧ x = squarefree s}
  have hclosed : ∀ k : ℕ, k ≤ n →
      ∀ (i : Fin n), i.val < k → ∀ x ∈ Sk k, generator i * x ∈ Sk k := by
    intro k hk
    induction k with
    | zero =>
      intro i hi; omega
    | succ k ih =>
      have hk_lt : k < n := by omega
      have hSk_le : Sk k ≤ Sk (k + 1) := by
        apply Submodule.span_mono
        rintro x ⟨s, hs, rfl⟩
        exact ⟨s, fun j hj => Nat.lt_succ_of_lt (hs j hj), rfl⟩
      have hgen_k_mem : ∀ x ∈ Sk k, generator ⟨k, hk_lt⟩ * x ∈ Sk (k + 1) := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨s, hs, rfl⟩
          have hnot : (⟨k, hk_lt⟩ : Fin n) ∉ s := fun h => Nat.lt_irrefl k (hs _ h)
          have heq : generator ⟨k, hk_lt⟩ * squarefree s = squarefree (insert ⟨k, hk_lt⟩ s) := by
            unfold squarefree
            rw [Finset.prod_insert hnot]
          rw [heq]
          refine Submodule.subset_span ⟨insert ⟨k, hk_lt⟩ s, fun j hj => ?_, rfl⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt (hs j hjs)
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      intro i hi x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨s, hs, rfl⟩
        by_cases hks : (⟨k, hk_lt⟩ : Fin n) ∈ s
        · set t := s.erase ⟨k, hk_lt⟩
          have ht : ∀ j ∈ t, j.val < k := by
            intro j hj
            have h1 := Finset.mem_erase.mp hj
            have h2 := hs j h1.2
            have hne : j.val ≠ k := fun h => h1.1 (Fin.ext h)
            omega
          have hsq : squarefree s = generator ⟨k, hk_lt⟩ * squarefree t := by
            unfold squarefree
            exact (Finset.mul_prod_erase s generator hks).symm
          have ht_mem : squarefree t ∈ Sk k := Submodule.subset_span ⟨t, ht, rfl⟩
          rw [hsq]
          by_cases hik : i.val < k
          · have hmul : generator i * (generator ⟨k, hk_lt⟩ * squarefree t) =
                generator ⟨k, hk_lt⟩ * (generator i * squarefree t) := by ring
            rw [hmul]
            exact hgen_k_mem _ (ih (by omega) i hik _ ht_mem)
          · have heq_i : i = ⟨k, hk_lt⟩ := Fin.ext (by dsimp; omega)
            subst heq_i
            have hsq2 : generator ⟨k, hk_lt⟩ * (generator ⟨k, hk_lt⟩ * squarefree t) =
                generator ⟨k, hk_lt⟩ ^ 2 * squarefree t := by ring
            rw [hsq2, hrel ⟨k, hk_lt⟩, Finset.mul_sum, Finset.sum_mul]
            refine Submodule.sum_mem _ fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hj_lt : j.val < k := hj
            have hrew : -2 * generator ⟨k, hk_lt⟩ * generator j * squarefree t =
                (-2 : ℂ) • (generator ⟨k, hk_lt⟩ * (generator j * squarefree t)) := by
              have h2 : (-2 : ℂ) = -((1 : ℂ) + 1) := by norm_num
              rw [h2, neg_smul, add_smul, one_smul]
              ring
            rw [hrew]
            exact Submodule.smul_mem _ _ (hgen_k_mem _ (ih (by omega) j hj_lt _ ht_mem))
        · have hs_lt : ∀ j ∈ s, j.val < k := by
            intro j hj
            have h2 := hs j hj
            have hne : j.val ≠ k := fun h => hks (by have hEq : (⟨k, hk_lt⟩ : Fin n) = j := Fin.ext h.symm; rwa [hEq])
            omega
          have hs_mem : squarefree s ∈ Sk k := Submodule.subset_span ⟨s, hs_lt, rfl⟩
          by_cases hik : i.val < k
          · exact hSk_le (ih (by omega) i hik _ hs_mem)
          · have heq_i : i = ⟨k, hk_lt⟩ := Fin.ext (by dsimp; omega)
            subst heq_i
            exact hgen_k_mem _ hs_mem
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  have hSn_eq : Sk n = Submodule.span ℂ (Set.range (squarefree (n := n))) := by
    dsimp only [Sk]; congr 1; ext x
    constructor
    · rintro ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩; exact ⟨s, fun i _ => i.isLt, rfl⟩
  have hmem : ∀ p : MvPolynomial (Fin n) ℂ, Ideal.Quotient.mk (relations n) p ∈ Sk n := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h1 : (1 : DotLine n) ∈ Sk n := by
        rw [hSn_eq]; exact Submodule.subset_span ⟨∅, by simp [squarefree]⟩
      have hC : Ideal.Quotient.mk (relations n) (MvPolynomial.C a) = algebraMap ℂ (DotLine n) a := rfl
      rw [hC, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ a h1
    | add p q hp hq =>
      rw [map_add]; exact Submodule.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, mul_comm]
      exact hclosed n le_rfl i i.isLt _ hp
  have hspan_top : Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
    rw [← hSn_eq, eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hmem p
  refine ⟨hspan_top, ?_⟩
  classical
  let S : Finset (DotLine n) := Finset.univ.image (squarefree (n := n))
  have hS : (S : Set (DotLine n)) = Set.range (squarefree (n := n)) := by
    ext x; simp [S]
  have h1 : Module.finrank ℂ (DotLine n) ≤ S.card := by
    have h := finrank_span_le_card (R := ℂ) (S : Set (DotLine n))
    have hcard : (S : Set (DotLine n)).toFinset = S := by ext x; simp
    rw [hcard, hS, hspan_top, finrank_top] at h
    exact h
  have h2 : S.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_image_le
  have h3 : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by
    simp [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  omega
