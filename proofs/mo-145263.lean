import OMAStatements.S_mo_145263

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq hp3 hpq hcons
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set m := (p + q) / 2
  have hsum : p + q = 2 * m := by omega
  have hpm : p < m := by omega
  have hmq : m < q := by omega
  have hm_not_prime : ¬ m.Prime := hcons m hpm hmq
  have hm_ge2 : 2 ≤ m := by omega
  have hm_len : 2 ≤ m.primeFactorsList.length := by
    by_contra hlt
    push Not at hlt
    have hm0 : m ≠ 0 := by omega
    have hprod := Nat.prod_primeFactorsList hm0
    match hlist : m.primeFactorsList with
    | [] =>
      rw [hlist] at hprod
      simp at hprod
      omega
    | [r] =>
      rw [hlist] at hprod
      simp at hprod
      have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
      rw [← hprod] at hm_not_prime
      exact hm_not_prime hr
    | _ :: _ :: _ =>
      rw [hlist] at hlt
      simp at hlt
  rw [hsum]
  have hperm := Nat.perm_primeFactorsList_mul (by norm_num : (2 : ℕ) ≠ 0) (by omega : m ≠ 0)
  rw [hperm.length_eq, List.length_append]
  have h2len : (2 : ℕ).primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime Nat.prime_two]
  omega
