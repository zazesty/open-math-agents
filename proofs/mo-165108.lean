import OMAStatements.S_mo_165108

theorem OMA.solution : type_of% @OMA.S_mo_165108.main := by
  intro x y z
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have h : (3 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h
    dsimp only [ω] at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
    have h1 : (1 : ℂ) = 3 * (n : ℂ) := by
      apply mul_right_cancel₀ h2piI
      linear_combination 3 * hn
    have h2 : (1 : ℤ) = 3 * n := by exact_mod_cast h1
    omega
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  have hinner : ∀ a : ℂ,
      ∏ j : Fin 3, (a + ω ^ (j : ℕ) * z) = a ^ 3 + z ^ 3 := by
    intro a
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
    linear_combination (a ^ 2 * z + a * z ^ 2 * ω) * hω2 + z ^ 3 * hω3
  simp_rw [hinner]
  unfold OMA.S_mo_165108.F
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  set S := x ^ 3 + y ^ 3 + z ^ 3
  set A := 3 * x * y * (x + y)
  set B := 3 * x * y * ω * (x + ω * y)
  set C := 3 * x * y * ω ^ 2 * (x + ω ^ 2 * y)
  have h1 : (x + y) ^ 3 + z ^ 3 = S + A := by dsimp only [S, A]; ring
  have h2 : (x + ω * y) ^ 3 + z ^ 3 = S + B := by dsimp only [S, B]; linear_combination y ^ 3 * hω3
  have h3 : (x + ω ^ 2 * y) ^ 3 + z ^ 3 = S + C := by
    dsimp only [S, C]; linear_combination y ^ 3 * (ω ^ 3 + 1) * hω3
  have hsum : A + B + C = 0 := by
    dsimp only [A, B, C]
    linear_combination (3 * x ^ 2 * y + 3 * x * y ^ 2 * (ω ^ 2 - ω + 1)) * hω2
  have hpair : A * B + B * C + C * A = -27 * x ^ 3 * y ^ 3 := by
    dsimp only [A, B, C]
    have h4 : ω ^ 4 = ω := by linear_combination ω * hω3
    have h5 : ω ^ 5 = ω ^ 2 := by linear_combination ω ^ 2 * hω3
    have h6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * hω3
    have hexp :
        3 * x * y * (x + y) * (3 * x * y * ω * (x + ω * y)) +
        3 * x * y * ω * (x + ω * y) * (3 * x * y * ω ^ 2 * (x + ω ^ 2 * y)) +
        3 * x * y * ω ^ 2 * (x + ω ^ 2 * y) * (3 * x * y * (x + y)) =
        9 * x ^ 2 * y ^ 2 * (x ^ 2 * (ω + ω ^ 2 + ω ^ 3) +
          x * y * (ω ^ 2 + ω + ω ^ 4 + ω ^ 2 + ω ^ 5 + ω ^ 4) +
          y ^ 2 * (ω ^ 2 + ω ^ 4 + ω ^ 6)) := by ring
    rw [hexp, hω3, h4, h5, h6]
    linear_combination (9 * x ^ 4 * y ^ 2 + 27 * x ^ 3 * y ^ 3 + 9 * x ^ 2 * y ^ 4) * hω2
  have hprod : A * B * C = 27 * x ^ 3 * y ^ 3 * (x ^ 3 + y ^ 3) := by
    dsimp only [A, B, C]
    have hfac : (x + y) * (x + ω * y) * (x + ω ^ 2 * y) = x ^ 3 + y ^ 3 := by
      linear_combination (x ^ 2 * y + x * y ^ 2 * ω) * hω2 + y ^ 3 * hω3
    calc 3 * x * y * (x + y) * (3 * x * y * ω * (x + ω * y)) * (3 * x * y * ω ^ 2 * (x + ω ^ 2 * y))
        = 27 * x ^ 3 * y ^ 3 * ω ^ 3 * ((x + y) * (x + ω * y) * (x + ω ^ 2 * y)) := by ring
      _ = 27 * x ^ 3 * y ^ 3 * 1 * (x ^ 3 + y ^ 3) := by rw [hω3, hfac]
      _ = 27 * x ^ 3 * y ^ 3 * (x ^ 3 + y ^ 3) := by ring
  rw [h1, h2, h3]
  have hexp : (S + A) * (S + B) * (S + C) = S ^ 3 + (A + B + C) * S ^ 2 + (A * B + B * C + C * A) * S + A * B * C := by ring
  rw [hexp, hsum, hpair, hprod]
  dsimp only [S]
  ring
