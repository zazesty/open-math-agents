import OMAStatements.S_mse_3626667

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  have hsig : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [pow_one, ArithmeticFunction.sigma_apply, hq.divisors]
    simp only [pow_one]
    rw [Finset.sum_pair hq.ne_one.symm, add_comm]
  rw [hsig] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  have h1 : 2 * n ^ 2 ≤ (q + 1) ^ 2 := by
    rw [← hprod]
    nlinarith
  nlinarith
