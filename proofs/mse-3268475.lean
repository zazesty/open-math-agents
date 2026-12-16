import OMAStatements.S_mse_3268475

theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  intro exponents
  induction exponents with
  | nil =>
    intro n m h
    simp only [OMA.S_mse_3268475.follows] at h
    subst h
    simp [OMA.S_mse_3268475.correction, Nat.ModEq]
  | cons e es ih =>
    intro n m h
    rcases h with ⟨n', hn', hrest⟩
    obtain ⟨heq, _⟩ := ih n' m hrest
    have hmain : 2 ^ (e :: es).sum * m = 3 ^ (e :: es).length * n + OMA.S_mse_3268475.correction (e :: es) := by
      simp only [List.sum_cons, List.length_cons, OMA.S_mse_3268475.correction, pow_add, pow_succ]
      calc 2 ^ e * 2 ^ es.sum * m = 2 ^ e * (2 ^ es.sum * m) := by ring
        _ = 2 ^ e * (3 ^ es.length * n' + OMA.S_mse_3268475.correction es) := by rw [heq]
        _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * OMA.S_mse_3268475.correction es := by ring
        _ = 3 ^ es.length * (3 * n + 1) + 2 ^ e * OMA.S_mse_3268475.correction es := by rw [hn']
        _ = 3 ^ es.length * 3 * n + (3 ^ es.length + 2 ^ e * OMA.S_mse_3268475.correction es) := by ring
    refine ⟨hmain, ?_⟩
    rw [hmain, Nat.ModEq]
    rw [mul_comm (3 ^ (e :: es).length) n, Nat.mul_add_mod]
