import OMAStatements.S_mo_472150

open OMA.S_mo_472150

private lemma jordan_one (k : ℕ) : jordan k 1 = 1 := by simp [jordan]

private lemma jordan_prime_pow (k p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    jordan k (p ^ e) = ((p : ℚ) ^ k) ^ e - ((p : ℚ) ^ k) ^ (e - 1) := by
  have he0 : e ≠ 0 := by omega
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [jordan, Nat.primeFactors_pow p he0, hp.primeFactors, Finset.prod_singleton]
  have hpow : ((p ^ e : ℕ) : ℚ) ^ k = ((p : ℚ) ^ k) ^ e := by
    push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hpow]
  have h1 : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
  conv_lhs => rw [h1, pow_succ]
  have hpk : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k hp0
  field_simp [hpk]
  rw [h1, pow_succ, show e - 1 + 1 - 1 = e - 1 by omega]; ring

private lemma jordan_mul_coprime (k : ℕ) {a b : ℕ} (hab : a.Coprime b) :
    jordan k (a * b) = jordan k a * jordan k b := by
  simp only [jordan]
  rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab)]
  push_cast; rw [mul_pow]; ring

private lemma sum_divisors_jordan_prime_pow (k p e : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, jordan k d = ((p ^ e : ℕ) : ℚ) ^ k := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hpow : ∀ m : ℕ, ((p ^ m : ℕ) : ℚ) ^ k = ((p : ℚ) ^ k) ^ m := fun m => by
    push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hpow e]
  induction e with
  | zero => simp [jordan_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, jordan_prime_pow k p (m + 1) hp (Nat.succ_pos m)]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [jordan_one]
  | prime_pow p e hp _ => exact sum_divisors_jordan_prime_pow k p e hp
  | coprime a b ha hb hab iha ihb =>
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have hmul : ∑ d ∈ (a * b).divisors, jordan k d =
        ∑ p ∈ a.divisors ×ˢ b.divisors, jordan k (p.1 * p.2) := by
      rw [hab.divisors_mul, Finset.sum_map]
      simpa using (Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p => jordan k (p.1 * p.2)))
    rw [hmul, Finset.sum_product]
    have hsum : ∀ x ∈ a.divisors, ∑ y ∈ b.divisors, jordan k (x * y) =
        jordan k x * ∑ y ∈ b.divisors, jordan k y := by
      intro x hx
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : x.Coprime y :=
        (hab.coprime_dvd_left (Nat.mem_divisors.mp hx).1).coprime_dvd_right (Nat.mem_divisors.mp hy).1
      exact jordan_mul_coprime k hxy
    rw [Finset.sum_congr rfl hsum, ← Finset.sum_mul, iha ha_pos, ihb hb_pos]
    push_cast; rw [mul_pow]
