import OMAStatements.S_mo_291946

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  have hnat : 2 * (∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k)) + (2 * z).choose z = 4 ^ z := by
    have hbij : ∑ k ∈ Finset.Icc 1 z, (2 * z).choose (z - k) = ∑ i ∈ Finset.range z, (2 * z).choose i := by
      refine Finset.sum_nbij (fun k => z - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_range] at hi
        refine ⟨z - i, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, ?_⟩
        dsimp only; omega
      · intro k _
        rfl
    rw [hbij]
    have hupper : ∑ i ∈ Finset.Ico (z + 1) (2 * z + 1), (2 * z).choose i = ∑ i ∈ Finset.range z, (2 * z).choose i := by
      refine Finset.sum_nbij (fun i => 2 * z - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
        dsimp only at hab
        omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_range] at hi
        refine ⟨2 * z - i, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, ?_⟩
        dsimp only; omega
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        exact (Nat.choose_symm (by omega)).symm
    have hsplit : ∑ i ∈ Finset.range (2 * z + 1), (2 * z).choose i =
        (∑ i ∈ Finset.range z, (2 * z).choose i) + (2 * z).choose z +
        (∑ i ∈ Finset.Ico (z + 1) (2 * z + 1), (2 * z).choose i) := by
      have h1 := (Finset.sum_range_add_sum_Ico (fun i => (2 * z).choose i) (by omega : z + 1 ≤ 2 * z + 1)).symm
      rw [h1, Finset.sum_range_succ]
    have htot : ∑ i ∈ Finset.range (2 * z + 1), (2 * z).choose i = 4 ^ z := by
      rw [Nat.sum_range_choose, pow_mul]
      norm_num
    omega
  have hq : (2 : ℚ) * (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) + ((2 * z).choose z : ℚ) = (4 : ℚ) ^ z := by
    exact_mod_cast hnat
  linarith
