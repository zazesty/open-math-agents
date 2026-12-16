import OMAStatements.S_mo_357473

open OMA.S_mo_357473

private lemma oddSqfree_iff (r N : ℕ) :
    OddSqfreeProd r N ↔ N % 2 = 1 ∧ (∀ p ∈ N.primeFactors, ¬ p ^ 2 ∣ N) ∧ N.primeFactors.card = r := by
  unfold OddSqfreeProd
  rw [Nat.odd_iff]
  constructor
  · rintro ⟨hodd, hsq, hcard⟩
    refine ⟨hodd, fun p hp hdvd => ?_, hcard⟩
    have hqp := Nat.prime_of_mem_primeFactors hp
    have hunit : IsUnit p := hsq p (by simpa [sq] using hdvd)
    exact hqp.ne_one (Nat.isUnit_iff.mp hunit)
  · rintro ⟨hodd, hnsq, hcard⟩
    refine ⟨hodd, ?_, hcard⟩
    have hN0 : N ≠ 0 := by omega
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hpp : p.Prime := Nat.prime_iff.mpr (Nat.irreducible_iff_prime.mp hp)
    have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans (dvd_mul_right p p) hdvd, hN0⟩
    exact hnsq p hmem (by simpa [sq] using hdvd)

private lemma check_7 :
    (7 % 2 = 1 ∧ (∀ p ∈ (7 : ℕ).primeFactors, ¬ p ^ 2 ∣ 7) ∧ (7 : ℕ).primeFactors.card = 1) ∧
    (∀ n ∈ Finset.range 8, n + Nat.totient n ≠ 7) ∧
    (∀ N ∈ Finset.range 7,
      (N % 2 = 1 ∧ (∀ p ∈ N.primeFactors, ¬ p ^ 2 ∣ N) ∧ N.primeFactors.card = 1) →
      ∃ n ∈ Finset.range 7, n + Nat.totient n = N) := by decide +kernel

private lemma check_35 :
    (35 % 2 = 1 ∧ (∀ p ∈ (35 : ℕ).primeFactors, ¬ p ^ 2 ∣ 35) ∧ (35 : ℕ).primeFactors.card = 2) ∧
    (∀ n ∈ Finset.range 36, n + Nat.totient n ≠ 35) ∧
    (∀ N ∈ Finset.range 35,
      (N % 2 = 1 ∧ (∀ p ∈ N.primeFactors, ¬ p ^ 2 ∣ N) ∧ N.primeFactors.card = 2) →
      ∃ n ∈ Finset.range 35, n + Nat.totient n = N) := by decide +kernel

private lemma check_195 :
    (195 % 2 = 1 ∧ (∀ p ∈ (195 : ℕ).primeFactors, ¬ p ^ 2 ∣ 195) ∧ (195 : ℕ).primeFactors.card = 3) ∧
    (∀ n ∈ Finset.range 196, n + Nat.totient n ≠ 195) ∧
    (∀ N ∈ Finset.range 195,
      (N % 2 = 1 ∧ (∀ p ∈ N.primeFactors, ¬ p ^ 2 ∣ N) ∧ N.primeFactors.card = 3) →
      ∃ n ∈ Finset.range 195, n + Nat.totient n = N) := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_357473.main := by
  refine ⟨⟨⟨(oddSqfree_iff 1 7).mpr check_7.1, fun n hn => check_7.2.1 n (Finset.mem_range.mpr (by omega)) hn⟩, ?_⟩,
          ⟨⟨(oddSqfree_iff 2 35).mpr check_35.1, fun n hn => check_35.2.1 n (Finset.mem_range.mpr (by omega)) hn⟩, ?_⟩,
          ⟨⟨(oddSqfree_iff 3 195).mpr check_195.1, fun n hn => check_195.2.1 n (Finset.mem_range.mpr (by omega)) hn⟩, ?_⟩⟩
  · rintro N ⟨hN, hno⟩
    by_contra hlt; push Not at hlt
    obtain ⟨n, _, hn⟩ := check_7.2.2 N (Finset.mem_range.mpr hlt) ((oddSqfree_iff 1 N).mp hN)
    exact hno n hn
  · rintro N ⟨hN, hno⟩
    by_contra hlt; push Not at hlt
    obtain ⟨n, _, hn⟩ := check_35.2.2 N (Finset.mem_range.mpr hlt) ((oddSqfree_iff 2 N).mp hN)
    exact hno n hn
  · rintro N ⟨hN, hno⟩
    by_contra hlt; push Not at hlt
    obtain ⟨n, _, hn⟩ := check_195.2.2 N (Finset.mem_range.mpr hlt) ((oddSqfree_iff 3 N).mp hN)
    exact hno n hn
