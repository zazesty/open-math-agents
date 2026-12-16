import OMAStatements.S_mo_458806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    by_cases hz0 : z = 0
    · exfalso
      exact h 2 Nat.prime_two (by simp [hz0])
    · by_cases h1 : z.natAbs = 1
      · rcases Int.natAbs_eq z with hpos | hneg
        · left; omega
        · right; omega
      · exfalso
        have hp : z.natAbs.minFac.Prime := Nat.minFac_prime h1
        have hd : z.natAbs.minFac ∣ z.natAbs := Nat.minFac_dvd z.natAbs
        exact h z.natAbs.minFac hp (Int.ofNat_dvd_left.mpr hd)
  · rintro (rfl | rfl) p hp hd
    · have : p ∣ 1 := Int.ofNat_dvd_left.mp hd
      exact hp.not_dvd_one this
    · have : p ∣ 1 := by
        simpa using Int.ofNat_dvd_left.mp hd
      exact hp.not_dvd_one this
