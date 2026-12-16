import OMAStatements.S_mo_48669

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p = 2
  · left; exact hp2
  · right
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have h2sub : (2 : ℤ) ∣ (p : ℤ) - 1 := by omega
    have hdvd_eval : ((p : ℤ) - 1) ∣ f.eval (p : ℤ) - f.eval 1 :=
      Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f
    have h2diff : (2 : ℤ) ∣ f.eval (p : ℤ) - f.eval 1 := h2sub.trans hdvd_eval
    have h2fp : (2 : ℤ) ∣ f.eval (p : ℤ) := by
      have := dvd_add h2diff he
      simpa using this
    rw [h] at h2fp
    have h2q : 2 ∣ q := by exact_mod_cast h2fp
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm
