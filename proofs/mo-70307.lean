import OMAStatements.S_mo_70307

open OMA.S_mo_70307

theorem OMA.solution : type_of% @OMA.S_mo_70307.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    unfold jacSq jac
    apply csInf_le_csInf (OrderBot.bddBelow _)
    · refine ⟨n, hn, fun a => ?_⟩
      let r := a % n
      refine ⟨n - r + 1 - (if r = 0 then n else 0), by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
      have hdiv := Nat.div_add_mod a n
      have hmod : (a + (n - r + 1 - if r = 0 then n else 0)) % n = 1 % n := by
        split_ifs with hr
        · have : a + (n - r + 1 - n) = n * (a / n) + 1 := by omega
          rw [this, Nat.mul_add_mod]
        · have hrlt : r < n := Nat.mod_lt a hn
          have : a + (n - r + 1 - 0) = n * (a / n + 1) + 1 := by
            have hmul : n * (a / n + 1) = n * (a / n) + n := by ring
            omega
          rw [this, Nat.mul_add_mod]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
      exact (Nat.coprime_one_left n).gcd_eq_one
    · rintro m ⟨hm, ha⟩; exact ⟨hm, fun s => ha (s ^ 2)⟩
  · unfold jac
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨by norm_num, fun a => ?_⟩
      have hmod : ∀ r < 42, ∃ i ∈ Finset.Icc 1 6, Nat.Coprime (r + i) 42 := by decide +kernel
      obtain ⟨i, hi, hcop⟩ := hmod (a % 42) (Nat.mod_lt a (by norm_num))
      rw [Finset.mem_Icc] at hi
      refine ⟨i, hi.1, hi.2, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod] at hcop
      simpa using hcop
    · rintro m ⟨_, ha⟩
      by_contra hlt; push Not at hlt
      obtain ⟨i, hi1, him, hcop⟩ := ha 31
      have hi5 : i ≤ 5 := by omega
      interval_cases i <;> norm_num at hcop
  · unfold jacSq
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨by norm_num, fun s => ?_⟩
      have hmod : ∀ r < 42, ∃ i ∈ Finset.Icc 1 4, Nat.Coprime (r ^ 2 + i) 42 := by decide +kernel
      obtain ⟨i, hi, hcop⟩ := hmod (s % 42) (Nat.mod_lt s (by norm_num))
      rw [Finset.mem_Icc] at hi
      refine ⟨i, hi.1, hi.2, ?_⟩
      have hsq : (s ^ 2 + i) % 42 = ((s % 42) ^ 2 + i) % 42 := by
        rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hsq]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcop
      exact hcop
    · rintro m ⟨_, ha⟩
      by_contra hlt; push Not at hlt
      obtain ⟨i, hi1, him, hcop⟩ := ha 13
      have hi3 : i ≤ 3 := by omega
      interval_cases i <;> norm_num at hcop
