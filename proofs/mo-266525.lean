import OMAStatements.S_mo_266525

open OMA.S_mo_266525

theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  have hrec : ∀ n : ℕ, 1 ≤ n →
      4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1) := by
    intro n hn
    unfold a
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hgn : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma (n : ℝ) :=
      Real.Gamma_add_one (ne_of_gt hn_pos)
    have hgn2 : Real.Gamma (((n : ℝ) + 1) + 1 / 2) =
        ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
      have heq : ((n : ℝ) + 1) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 := by ring
      rw [heq]
      exact Real.Gamma_add_one (by linarith)
    have hpush : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hpush, hgn, hgn2]
    have h1 : (n : ℝ) + 1 / 2 ≠ 0 := by linarith
    have h2 : (n : ℝ) + 1 + 1 / 2 ≠ 0 := by linarith
    have h3 : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
    field_simp [h1, h2, h3]
    ring
  refine ⟨hrec, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have ha1 : a 1 = 8 / (3 * Real.pi) := by
      unfold a
      have hg1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
      have hg32 : Real.Gamma ((1 : ℝ) + 1 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        have h : (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 := by ring
        rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      simp only [Nat.cast_one]
      rw [hg1, hg32]
      have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hsq_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
      field_simp [hpi, hsq_ne]
      rw [hsq]
      ring
    rw [ha1]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
    ring
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hr := hrec m hm
    have hpush : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hpush]
    linarith
