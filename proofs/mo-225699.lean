import OMAStatements.S_mo_225699

theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp hp7
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2k : 2 * ((p - 3) / 2) = p - 3 := by omega
  refine ⟨⟨by omega, by norm_num, by norm_num⟩, by omega, ?_⟩
  have hsq : ((2 : ℤ) ^ ((p - 3) / 2)) ^ 2 = (2 : ℤ) ^ (p - 3) := by
    rw [← pow_mul, mul_comm, h2k]
  have hp_eq : (2 : ℤ) ^ p = 8 * (2 : ℤ) ^ (p - 3) := by
    have : p = 3 + (p - 3) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  rw [mul_pow, hsq, hp_eq, one_pow, mul_one]
  ring
