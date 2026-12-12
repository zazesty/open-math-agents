import OMAStatements.S_mo_472150

open OMA.S_mo_472150

private lemma jordan_one (k : ℕ) : jordan k 1 = 1 := by
  simp [jordan]

private lemma jordan_mul_coprime (k : ℕ) {a b : ℕ} (h : Nat.Coprime a b) :
    jordan k (a * b) = jordan k a * jordan k b := by
  unfold jordan
  rw [Nat.cast_mul, mul_pow, h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  ring

private lemma jordan_prime_pow (k p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    jordan k (p ^ e) = (p : ℚ) ^ (e * k) - (p : ℚ) ^ ((e - 1) * k) := by
  unfold jordan
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]
  rw [Nat.cast_pow, ← pow_mul, mul_sub, mul_one, mul_one_div]
  have hsub : (p : ℚ) ^ (e * k) / (p : ℚ) ^ k = (p : ℚ) ^ ((e - 1) * k) := by
    have hpow : e * k = (e - 1) * k + k := by
      cases e with
      | zero => omega
      | succ e' => simp [Nat.add_mul]
    rw [hpow, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero k hp0)]
  rw [hsub]

private lemma sum_divisors_jordan_prime_pow (k p e : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, jordan k d = (p ^ e : ℚ) ^ k := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero =>
    simp [jordan_one]
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, jordan_prime_pow k p (e + 1) hp (by omega)]
    simp only [Nat.add_sub_cancel, ← pow_mul, Nat.cast_pow]
    ring

private lemma sum_divisors_mul_coprime (k : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, jordan k d =
      (∑ d1 ∈ a.divisors, jordan k d1) * (∑ d2 ∈ b.divisors, jordan k d2) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha hb⟩
  · intro p hp q hq heq
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp hq
    have hc1 : Nat.Coprime p.1 q.2 := hcop.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hq.2.1
    have hc2 : Nat.Coprime q.1 p.2 := hcop.coprime_dvd_left hq.1.1 |>.coprime_dvd_right hp.2.1
    have h1 : p.1 ∣ q.1 := hc1.dvd_of_dvd_mul_right ⟨p.2, heq.symm⟩
    have h2 : q.1 ∣ p.1 := hc2.dvd_of_dvd_mul_right ⟨q.2, heq⟩
    have hp1q1 : p.1 = q.1 := Nat.dvd_antisymm h1 h2
    have hp1pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero ha)
    have hp2q2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1pos (by simpa [hp1q1] using heq)
    exact Prod.ext hp1q1 hp2q2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩
    · have h1 := hcop.gcd_mul d
      rw [Nat.gcd_eq_left hd.1] at h1
      exact h1.symm
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    exact (jordan_mul_coprime k (hcop.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hp.2.1)).symm

theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [jordan_one]
  | prime_pow p e hp he =>
    simpa [Nat.cast_pow] using sum_divisors_jordan_prime_pow k p e hp
  | coprime a b ha hb hcop iha ihb =>
    rw [sum_divisors_mul_coprime k (by omega) (by omega) hcop, iha (by omega), ihb (by omega)]
    rw [Nat.cast_mul, mul_pow]
