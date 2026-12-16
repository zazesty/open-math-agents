import OMAStatements.S_mo_410216

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, by ring, ?_, ?_⟩
  · refine ⟨Polynomial.C (-1 / 2 : ℚ), Polynomial.C (1 / 4 : ℚ) * Polynomial.X, ?_⟩
    have h1 : Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X ^ 2 - 2) =
        Polynomial.C (-1 / 2 : ℚ) * Polynomial.X ^ 2 + 1 := by
      rw [mul_sub, show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← map_mul]
      norm_num
    have h2 : Polynomial.C (1 / 4 : ℚ) * Polynomial.X * (2 * Polynomial.X) =
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl]
      calc Polynomial.C (1 / 4 : ℚ) * Polynomial.X * (Polynomial.C 2 * Polynomial.X)
          = (Polynomial.C (1 / 4 : ℚ) * Polynomial.C 2) * Polynomial.X ^ 2 := by ring
        _ = Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 := by rw [← map_mul]; norm_num
    rw [h1, h2]
    calc Polynomial.C (-1 / 2 : ℚ) * Polynomial.X ^ 2 + 1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2
        = (Polynomial.C (-1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ)) * Polynomial.X ^ 2 + 1 := by ring
      _ = 1 := by rw [← map_add]; norm_num
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
