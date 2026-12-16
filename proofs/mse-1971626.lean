import OMAStatements.S_mse_1971626

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn huniq
  by_contra h4
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
  · have hk_odd : Odd k := by
      rw [Nat.odd_iff]
      omega
    have hcop : Nat.Coprime 2 k := by
      rw [Nat.coprime_two_left]
      exact hk_odd
    have htot : k.totient = (k + k).totient := by
      rw [← two_mul, Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have hkeq := huniq k htot
    omega
  · have hcop : Nat.Coprime 2 n := by
      rw [Nat.coprime_two_left]
      exact hodd
    have htot : (2 * n).totient = n.totient := by
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
    have hneq := huniq (2 * n) htot
    omega
