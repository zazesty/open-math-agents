import OMAStatements.S_mo_346123

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  by_cases hdvd : (p : ℤ) ∣ x
  · rcases hdvd with ⟨k, rfl⟩
    have hgcd : (Int.gcd ((p : ℤ) * k) (p : ℤ) : ℤ) = (p : ℤ) := by
      have h1 : Int.gcd ((p : ℤ) * k) (p : ℤ) = p := by
        rw [Int.gcd_comm]
        have hd : (p : ℤ) ∣ (p : ℤ) * k := dvd_mul_right _ _
        have hnat : p ∣ ((p : ℤ) * k).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact dvd_mul_right _ _
        rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_eq_left hnat]
      exact_mod_cast h1
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hdiv : (p : ℤ) ^ 2 / (p : ℤ) = (p : ℤ) := by
      rw [sq, Int.mul_ediv_cancel_left _ hp0]
    refine ⟨!![1, 0; -k, 1], !![1, 0; 0, 1], ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]
    · rw [hgcd, hdiv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring
  · have hcop : Int.gcd x (p : ℤ) = 1 := by
      have hnat : ¬ p ∣ x.natAbs := by
        intro h
        apply hdvd
        exact Int.ofNat_dvd_left.mpr h
      rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
      exact hp.coprime_iff_not_dvd.mpr hnat
    have hgcd : (Int.gcd x (p : ℤ) : ℤ) = 1 := by exact_mod_cast hcop
    have hbez : x * Int.gcdA x (p : ℤ) + (p : ℤ) * Int.gcdB x (p : ℤ) = 1 := by
      have h := Int.gcd_eq_gcd_ab x (p : ℤ)
      rw [hgcd] at h
      linarith
    set a := Int.gcdA x (p : ℤ)
    set b := Int.gcdB x (p : ℤ)
    refine ⟨!![b, a; -x, (p : ℤ)], !![1, -a * (p : ℤ); 0, 1], ?_, ?_, ?_⟩
    · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hdet : b * (p : ℤ) - a * -x = 1 := by linarith
      rw [hdet]
      exact isUnit_one
    · simp [Matrix.det_fin_two]
    · rw [hgcd, Int.ediv_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;>
        (try linarith) <;> linear_combination -a * (p : ℤ) * hbez
