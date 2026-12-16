import OMAStatements.S_mo_364413

open OMA.S_mo_364413

private def powMod (b e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := powMod b (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * (b % m)) % m

private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with he0 hpar
    · subst he0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by norm_num)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add, Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by norm_num)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_add, pow_one, Nat.mul_mod, Nat.mul_mod]
      simp

private lemma isLeast_order (r k M : ℕ) (hM : 1 < M) (hk : 0 < k)
    (hpow : powMod r k M = 1)
    (hdiv : ∀ p ∈ k.primeFactors, powMod r (k / p) M ≠ 1) :
    IsLeast {m : ℕ | 0 < m ∧ r ^ m ≡ 1 [MOD M]} k := by
  have : Fact (1 < M) := ⟨hM⟩
  have h1mod : 1 % M = 1 := Nat.mod_eq_of_lt hM
  have hpow' : (r : ZMod M) ^ k = 1 := by
    have h := powMod_eq r k M
    rw [hpow] at h
    haveI : NeZero M := ⟨by omega⟩
    apply ZMod.val_injective
    rw [← Nat.cast_pow, ZMod.val_natCast, ← h, ZMod.val_one]
  have hord : orderOf (r : ZMod M) = k := by
    apply orderOf_eq_of_pow_and_pow_div_prime hk hpow'
    intro p hp hdvd hbad
    apply hdiv p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)
    rw [powMod_eq]
    haveI : NeZero M := ⟨by omega⟩
    have hv := congr_arg ZMod.val hbad
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hv
    exact hv
  constructor
  · refine ⟨hk, ?_⟩
    rw [Nat.ModEq, ← powMod_eq, hpow, h1mod]
  · rintro m ⟨hm, hmod⟩
    have hm1 : (r : ZMod M) ^ m = 1 := by
      haveI : NeZero M := ⟨by omega⟩
      apply ZMod.val_injective
      rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one]
      rw [Nat.ModEq, h1mod] at hmod
      exact hmod
    have hd : k ∣ m := hord ▸ orderOf_dvd_of_pow_eq_one hm1
    exact Nat.le_of_dvd hm hd

private lemma check_primorial :
    primorial 2 = 2 ∧ primorial 3 = 6 ∧ primorial 5 = 30 ∧ primorial 7 = 210 ∧
    primorial 11 = 2310 ∧ primorial 13 = 30030 ∧ primorial 17 = 510510 ∧
    primorial 19 = 9699690 ∧ primorial 23 = 223092870 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, fun p h1 h2 => by dsimp at h1 h2; omega, ?_⟩
    rw [check_primorial.1]; exact isLeast_order 3 1 2 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  · refine ⟨by decide, by decide, fun p h1 h2 => by interval_cases p <;> decide, ?_⟩
    rw [check_primorial.2.1]; exact isLeast_order 5 2 6 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  · refine ⟨by decide, by decide, fun p h1 h2 => by interval_cases p <;> decide, ?_⟩
    rw [check_primorial.2.2.1]; exact isLeast_order 7 4 30 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  · refine ⟨by decide, by decide, fun p h1 h2 => by interval_cases p <;> decide, ?_⟩
    rw [check_primorial.2.2.2.1]; exact isLeast_order 11 6 210 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  · refine ⟨by decide, by decide, fun p h1 h2 => by interval_cases p <;> decide, ?_⟩
    rw [check_primorial.2.2.2.2.1]; exact isLeast_order 13 20 2310 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  · refine ⟨by decide, by decide, fun p h1 h2 => by interval_cases p <;> decide, ?_⟩
    rw [check_primorial.2.2.2.2.2.1]; exact isLeast_order 17 60 30030 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  · refine ⟨by decide, by decide, fun p h1 h2 => by interval_cases p <;> decide, ?_⟩
    rw [check_primorial.2.2.2.2.2.2.1]; exact isLeast_order 19 120 510510 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  · refine ⟨by decide, by decide, fun p h1 h2 => by interval_cases p <;> decide, ?_⟩
    rw [check_primorial.2.2.2.2.2.2.2.1]; exact isLeast_order 23 144 9699690 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  · refine ⟨by decide, by decide, fun p h1 h2 => by interval_cases p <;> decide, ?_⟩
    rw [check_primorial.2.2.2.2.2.2.2.2]; exact isLeast_order 29 7920 223092870 (by omega) (by omega) (by decide +kernel) (by decide +kernel)
