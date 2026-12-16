import OMAStatements.S_mse_3385196

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k hEq
  have hsim : OMA.S_mse_3385196.similarity 1 (2 * S) = (2 * (S : ℚ) + 1) / (4 * (S : ℚ)) := by
    unfold OMA.S_mse_3385196.similarity
    have hgcd : Nat.gcd 1 (2 * S) = 1 := Nat.gcd_one_left _
    rw [hgcd]
    push_cast
    ring
  rw [hsim] at hEq
  have hS0 : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2S1 : (2 * (S : ℚ) + 1) ≠ 0 := by positivity
  have hmul : (4 * S ^ 2 : ℚ) = (k : ℚ) * (2 * S + 1) := by
    have : (S : ℚ) / ((2 * (S : ℚ) + 1) / (4 * (S : ℚ))) = 4 * (S : ℚ) ^ 2 / (2 * (S : ℚ) + 1) := by
      field_simp [hS0, h2S1]
    rw [this] at hEq
    exact (div_eq_iff h2S1).mp hEq
  have hnat : 4 * S ^ 2 = k * (2 * S + 1) := by
    exact_mod_cast hmul
  have hdvd : (2 * S + 1) ∣ 4 * S ^ 2 := ⟨k, by linarith⟩
  have h4 : 4 * S ^ 2 = (2 * S + 1) * (2 * S - 1) + 1 := by
    zify [show 1 ≤ 2 * S by omega]
    ring
  rw [h4] at hdvd
  have hdvd1 : (2 * S + 1) ∣ 1 := (Nat.dvd_add_right ⟨2 * S - 1, rfl⟩).mp hdvd
  have hle : 2 * S + 1 ≤ 1 := Nat.le_of_dvd (by omega) hdvd1
  omega
