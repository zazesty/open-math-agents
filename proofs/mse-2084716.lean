import OMAStatements.S_mse_2084716

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  intro n
  induction n with
  | zero =>
    simp [OMA.S_mse_2084716.aTerm, OMA.S_mse_2084716.bTerm]
  | succ k ih =>
    rcases ih with ⟨ha, hb⟩
    constructor
    · rw [OMA.S_mse_2084716.aTerm, ha]
      have h1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have h2 : (3 * (k + 1) + 2).factorial = (3 * k + 5) * (3 * k + 4) * (3 * k + 3) * (3 * k + 2).factorial := by
        rw [show 3 * (k + 1) + 2 = 3 * k + 5 by omega,
            Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [h1, h2, Nat.factorial_succ k]
      push_cast
      have hf1 : ((3 * k + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h34 : (k : ℚ) + 4 / 3 ≠ 0 := by positivity
      have h35 : (k : ℚ) + 5 / 3 ≠ 0 := by positivity
      have h3k3 : 3 * (k : ℚ) + 3 ≠ 0 := by positivity
      have h3k4 : 3 * (k : ℚ) + 4 ≠ 0 := by positivity
      have h3k5 : 3 * (k : ℚ) + 5 ≠ 0 := by positivity
      field_simp [hf1, h34, h35, h3k3, h3k4, h3k5]
      ring
    · rw [OMA.S_mse_2084716.bTerm, hb]
      have hch : ∀ m : ℕ, 1 ≤ m →
          (Nat.choose (3 * (m + 1)) (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((2 * m + 2 : ℕ) : ℚ) * ((2 * m + 1 : ℕ) : ℚ) =
          (Nat.choose (3 * m) m : ℚ) * ((3 * m + 3 : ℕ) : ℚ) * ((3 * m + 2 : ℕ) : ℚ) * ((3 * m + 1 : ℕ) : ℚ) := by
        intro m _
        have hnat : Nat.choose (3 * (m + 1)) (m + 1) * (m + 1) * (2 * m + 2) * (2 * m + 1) =
            Nat.choose (3 * m) m * (3 * m + 3) * (3 * m + 2) * (3 * m + 1) := by
          have hf1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * (m + 1) by omega)
          have hf2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
          have hsub1 : 3 * (m + 1) - (m + 1) = 2 * m + 2 := by omega
          have hsub2 : 3 * m - m = 2 * m := by omega
          rw [hsub1] at hf1
          rw [hsub2] at hf2
          have hfac3 : (3 * (m + 1)).factorial = (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
            rw [show 3 * (m + 1) = 3 * m + 3 by omega,
                Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
            ring
          have hfac2 : (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; ring
          have hfac1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
          have hpos : 0 < m.factorial * (2 * m).factorial :=
            Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (2 * m))
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc Nat.choose (3 * (m + 1)) (m + 1) * (m + 1) * (2 * m + 2) * (2 * m + 1) * (m.factorial * (2 * m).factorial)
              = Nat.choose (3 * (m + 1)) (m + 1) * ((m + 1) * m.factorial) * ((2 * m + 2) * (2 * m + 1) * (2 * m).factorial) := by ring
            _ = Nat.choose (3 * (m + 1)) (m + 1) * (m + 1).factorial * (2 * m + 2).factorial := by rw [hfac1, hfac2]
            _ = (3 * (m + 1)).factorial := hf1
            _ = (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := hfac3
            _ = (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (Nat.choose (3 * m) m * m.factorial * (2 * m).factorial) := by rw [← hf2]
            _ = Nat.choose (3 * m) m * (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (m.factorial * (2 * m).factorial) := by ring
        exact_mod_cast hnat
      have hrel := hch (k + 1) (by omega)
      have hc1 : (Nat.choose (3 * (k + 1)) (k + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hd1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hd2 : ((k + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h34 : (k : ℚ) + 4 / 3 ≠ 0 := by positivity
      have h35 : (k : ℚ) + 5 / 3 ≠ 0 := by positivity
      have hden : ((k + 1 + 1 : ℕ) : ℚ) * ((2 * (k + 1) + 2 : ℕ) : ℚ) * ((2 * (k + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hc2_eq : (Nat.choose (3 * (k + 1 + 1)) (k + 1 + 1) : ℚ) =
          (Nat.choose (3 * (k + 1)) (k + 1) : ℚ) * ((3 * (k + 1) + 3 : ℕ) : ℚ) *
          ((3 * (k + 1) + 2 : ℕ) : ℚ) * ((3 * (k + 1) + 1 : ℕ) : ℚ) /
          (((k + 1 + 1 : ℕ) : ℚ) * ((2 * (k + 1) + 2 : ℕ) : ℚ) * ((2 * (k + 1) + 1 : ℕ) : ℚ)) := by
        rw [eq_div_iff hden]
        linarith [hrel]
      rw [hc2_eq]
      push_cast
      have h1 : (3 * ((k : ℚ) + 1) + 3) ≠ 0 := by positivity
      have h2 : (3 * ((k : ℚ) + 1) + 2) ≠ 0 := by positivity
      have h3 : (3 * ((k : ℚ) + 1) + 1) ≠ 0 := by positivity
      have h4 : (2 * ((k : ℚ) + 1) + 2) ≠ 0 := by positivity
      have h5 : (2 * ((k : ℚ) + 1) + 1) ≠ 0 := by positivity
      field_simp [hc1, hd1, hd2, h34, h35, h1, h2, h3, h4, h5]
      ring
