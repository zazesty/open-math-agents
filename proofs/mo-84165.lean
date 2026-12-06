import OMAStatements.S_mo_84165

open MvPolynomial
open OMA.S_mo_84165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  have hpsi : (-1 : ℂ) ^ 5 ≠ 1 := by norm_num
  have hz_ne : (fun _ : Fin 5 => (1 : ℂ)) ≠ 0 := by
    intro h0; have := congr_fun h0 0; norm_num at this
  have hF : eval (fun _ : Fin 5 => (1 : ℂ)) (F (-1)) = 0 := by
    simp [F, Fin.sum_univ_five, Fin.prod_univ_five]
    norm_num
  obtain ⟨i, hi⟩ := h (-1) hpsi (fun _ => 1) hz_ne hF
  apply hi
  have hp : pderiv i (F (-1)) =
      (5 : MvPolynomial (Fin 5) ℂ) * X i ^ 4 +
      C (5 * (-1 : ℂ)) * ∏ j ∈ Finset.univ.erase i, X j := by
    unfold F
    rw [map_add, map_sum, pderiv_C_mul]
    congr 1
    · rw [Finset.sum_eq_single i]
      · rw [pderiv_pow, pderiv_X_self, mul_one]
        push_cast; ring
      · intro j _ hji
        rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    · congr 1
      have hprod : (∏ j : Fin 5, (X j : MvPolynomial (Fin 5) ℂ)) =
          X i * ∏ j ∈ Finset.univ.erase i, X j :=
        (Finset.mul_prod_erase Finset.univ (fun j => (X j : MvPolynomial (Fin 5) ℂ)) (Finset.mem_univ i)).symm
      rw [hprod, Derivation.leibniz, pderiv_X_self]
      have hzero : ∀ s : Finset (Fin 5), i ∉ s →
          pderiv i (∏ j ∈ s, (X j : MvPolynomial (Fin 5) ℂ)) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a t hat ih =>
          intro hi_not
          have hai : a ≠ i := fun h => hi_not (h ▸ Finset.mem_insert_self a t)
          have hit : i ∉ t := fun h => hi_not (Finset.mem_insert_of_mem h)
          rw [Finset.prod_insert hat, Derivation.leibniz, pderiv_X_of_ne hai, ih hit, smul_zero, smul_zero, add_zero]
      have hzero' := hzero (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)
      rw [hzero', smul_zero, zero_add, smul_eq_mul, mul_one]
  rw [hp]
  simp
