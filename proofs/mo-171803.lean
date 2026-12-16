import OMAStatements.S_mo_171803

private lemma cone_abs_lt_one {i : Fin 3} {b : Bool} {y : OMA.S_mo_171803.Point}
    (h : OMA.S_mo_171803.cone i b y) (j : Fin 3) : |y j| < 1 := by
  rcases h with ⟨hpos, hlt1, hsum⟩
  by_cases hji : j = i
  · subst hji
    unfold OMA.S_mo_171803.height at hpos hlt1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpos hlt1
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  · have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have hle : (y j) ^ 2 ≤ ∑ k ∈ Finset.univ.erase i, (y k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (y k)) hmem
    have hsq : (y j) ^ 2 < 1 := by
      have hh2 : (OMA.S_mo_171803.height i b y) ^ 2 < 1 := by nlinarith
      linarith
    nlinarith [sq_abs (y j)]

theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  constructor
  · intro c d hne x ⟨hc, hd⟩
    have hcell : c.1 = d.1 := by
      funext j
      have h1 := cone_abs_lt_one hc j
      have h2 := cone_abs_lt_one hd j
      have hdiff : |(2 : ℝ) * ((d.1 j : ℝ) - (c.1 j : ℝ))| < 2 := by
        have heq : (2 : ℝ) * ((d.1 j : ℝ) - (c.1 j : ℝ)) =
            (x j - 2 * (c.1 j : ℝ)) - (x j - 2 * (d.1 j : ℝ)) := by ring
        rw [heq]
        calc |(x j - 2 * (c.1 j : ℝ)) - (x j - 2 * (d.1 j : ℝ))|
            ≤ |x j - 2 * (c.1 j : ℝ)| + |x j - 2 * (d.1 j : ℝ)| := abs_sub _ _
          _ < 1 + 1 := add_lt_add h1 h2
          _ = 2 := by norm_num
      have habs : |(d.1 j : ℝ) - (c.1 j : ℝ)| < 1 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdiff
        linarith
      have hint : |d.1 j - c.1 j| < 1 := by
        exact_mod_cast habs
      have hzero : d.1 j - c.1 j = 0 := Int.abs_lt_one_iff.mp hint
      omega
    rcases c with ⟨c1, ci, cb⟩
    rcases d with ⟨d1, di, db⟩
    dsimp only at hcell
    subst hcell
    unfold OMA.S_mo_171803.translated at hc hd
    dsimp only at hc hd
    set y : OMA.S_mo_171803.Point := fun j => x j - 2 * (c1 j : ℝ)
    by_cases hij : ci = di
    · subst hij
      have hbn : cb ≠ db := by
        intro h; subst h; exact hne rfl
      have h1 := hc.1
      have h2 := hd.1
      unfold OMA.S_mo_171803.height at h1 h2
      cases cb <;> cases db <;> simp_all <;> linarith
    · have h1 : (y di) ^ 2 < (OMA.S_mo_171803.height ci cb y) ^ 2 := by
        have hmem : di ∈ Finset.univ.erase ci := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ di⟩
        exact lt_of_le_of_lt (Finset.single_le_sum (fun k _ => sq_nonneg (y k)) hmem) hc.2.2
      have h2 : (y ci) ^ 2 < (OMA.S_mo_171803.height di db y) ^ 2 := by
        have hmem : ci ∈ Finset.univ.erase di := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ ci⟩
        exact lt_of_le_of_lt (Finset.single_le_sum (fun k _ => sq_nonneg (y k)) hmem) hd.2.2
      have hsq1 : (OMA.S_mo_171803.height ci cb y) ^ 2 = (y ci) ^ 2 := by
        unfold OMA.S_mo_171803.height; cases cb <;> simp
      have hsq2 : (OMA.S_mo_171803.height di db y) ^ 2 = (y di) ^ 2 := by
        unfold OMA.S_mo_171803.height; cases db <;> simp
      linarith
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
