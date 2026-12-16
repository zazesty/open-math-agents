import OMAStatements.S_mo_23916

open OMA.S_mo_23916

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

private lemma pow_mod_of_flt (a e r : ℕ) (hmod : e % 622300 = r) (ha : (a : ZMod 622301) ≠ 0) :
    a ^ e % 622301 = a ^ r % 622301 := by
  have hp : Nat.Prime 622301 := by norm_num
  haveI : Fact (Nat.Prime 622301) := ⟨hp⟩
  have hflt : (a : ZMod 622301) ^ e = (a : ZMod 622301) ^ r := by
    have hdiv := Nat.div_add_mod e 622300
    rw [hmod] at hdiv
    conv_lhs => rw [← hdiv, pow_add, pow_mul]
    rw [ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]
  have h1 := congr_arg ZMod.val hflt
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.val_natCast, ZMod.val_natCast] at h1
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have hne : ((113317 : ℕ) : ZMod 622301) ≠ 0 := by
    intro h
    have hval := congr_arg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by norm_num), ZMod.val_zero] at hval
    omega
  have hexp : 202000 ^ 102007 % 622300 = 86500 := by
    rw [← powMod_eq]
    decide +kernel
  rw [pow_mod_of_flt 113317 (202000 ^ 102007) 86500 hexp hne, ← powMod_eq]
  decide +kernel
