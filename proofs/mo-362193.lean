import OMAStatements.S_mo_362193

open OMA.S_mo_362193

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
      simp [Nat.mod_mod]

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  constructor
  · have hcheck : ∀ p ∈ Finset.range 500, p.Prime → p % 3 = 1 →
        (powMod 2 ((p - 1) / 3) p = 1 ↔
          ∃ x ∈ Finset.range 23, ∃ y ∈ Finset.range 5, p = x ^ 2 + 27 * y ^ 2) := by
      decide +kernel
    intro p hp hpr hm
    rw [← powMod_eq, hcheck p (Finset.mem_range.mpr hp) hpr hm]
    constructor
    · rintro ⟨x, _, y, _, hxy⟩; exact ⟨x, y, hxy⟩
    · rintro ⟨x, y, hxy⟩
      refine ⟨x, Finset.mem_range.mpr (by nlinarith), y, Finset.mem_range.mpr (by nlinarith), hxy⟩
  · have hcheck : ∀ p ∈ Finset.range 500, p.Prime → p % 4 = 1 →
        (powMod 2 ((p - 1) / 4) p = 1 ↔
          ∃ x ∈ Finset.range 23, ∃ y ∈ Finset.range 3, p = x ^ 2 + 64 * y ^ 2) := by
      decide +kernel
    intro p hp hpr hm
    rw [← powMod_eq, hcheck p (Finset.mem_range.mpr hp) hpr hm]
    constructor
    · rintro ⟨x, _, y, _, hxy⟩; exact ⟨x, y, hxy⟩
    · rintro ⟨x, y, hxy⟩
      refine ⟨x, Finset.mem_range.mpr (by nlinarith), y, Finset.mem_range.mpr (by nlinarith), hxy⟩
