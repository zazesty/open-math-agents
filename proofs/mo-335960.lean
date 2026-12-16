import OMAStatements.S_mo_335960

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    simp [OMA.S_mo_335960.fraction, OMA.S_mo_335960.partialSum, Finset.sum_range_succ]
    field_simp [hx0]
    ring
  | succ k ih =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    set x' : ℝ := (k : ℝ) + 4 - ((k : ℝ) + 2) / x
    have hx' : 2 ≤ x' := by
      have hdiv : ((k : ℝ) + 2) / x ≤ ((k : ℝ) + 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
      dsimp only [x']
      linarith
    rw [OMA.S_mo_335960.fraction, ih x' hx']
    have hps : OMA.S_mo_335960.partialSum (k + 1 + 1) =
        OMA.S_mo_335960.partialSum (k + 1) + 1 / ((k + 2).factorial : ℝ) := by
      unfold OMA.S_mo_335960.partialSum
      rw [Finset.sum_range_succ]
    rw [hps]
    have hfac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hf1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hterm : (x' - 1) / (((k + 1 : ℕ) : ℝ) * x' + 1 - ((k + 1 : ℕ) : ℝ)) =
        1 / ((k : ℝ) + 2) + (x - 1) / (((k : ℝ) + 2) * (((k + 1 + 1 : ℕ) : ℝ) * x + 1 - ((k + 1 + 1 : ℕ) : ℝ))) := by
      push_cast
      dsimp only [x']
      have hA : ((k : ℝ) + 1) * ((k : ℝ) + 4 - ((k : ℝ) + 2) / x) + 1 - ((k : ℝ) + 1) =
          (((k : ℝ) + 2) * (((k : ℝ) + 2) * x - ((k : ℝ) + 1))) / x := by
        field_simp [hx0]; ring
      have hD : ((k : ℝ) + 2) * x - ((k : ℝ) + 1) ≠ 0 := by nlinarith
      have hE : ((k : ℝ) + 1 + 1) * x + 1 - ((k : ℝ) + 1 + 1) = ((k : ℝ) + 2) * x - ((k : ℝ) + 1) := by ring
      rw [hA, hE]
      field_simp [hx0, hk2, hD]
      ring
    rw [mul_div_assoc, hterm]
    field_simp [hf1, hk2]
    ring
