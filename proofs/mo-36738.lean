import OMAStatements.S_mo_36738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hne1 : n ≠ 1 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime hne1
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
  constructor
  · rintro (hprime | ⟨a, b, ha, hb, hab⟩)
    · left
      rw [hprime.minFac_eq, Nat.div_self (by omega)]
    · right
      have hdiv : n.minFac ∣ a * b := hab ▸ hdvd
      rcases hp.dvd_mul.mp hdiv with hpa | hpb
      · have heq : n.minFac = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp hpa
        have hq : n / n.minFac = b := by
          rw [heq, hab, Nat.mul_div_cancel_left b ha.pos]
        rw [hq]; exact hb
      · have heq : n.minFac = b := (Nat.prime_dvd_prime_iff_eq hp hb).mp hpb
        have hq : n / n.minFac = a := by
          rw [heq, hab, Nat.mul_div_cancel a hb.pos]
        rw [hq]; exact ha
  · rintro (h1 | hq)
    · left
      rw [h1, mul_one] at hmul
      exact hmul ▸ hp
    · right
      exact ⟨n.minFac, n / n.minFac, hp, hq, hmul.symm⟩
