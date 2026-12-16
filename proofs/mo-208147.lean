import OMAStatements.S_mo_208147
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, hxy⟩
    have ha : (a.gcd b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hb : (a.gcd b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have hd : (a.gcd b : ℤ) ∣ (n : ℤ) := by
      rw [← hxy]
      exact dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y)
    exact Int.ofNat_dvd.mp hd
  · rintro ⟨k, hk⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    have hbez : (a.gcd b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    have hcast : (n : ℤ) = (a.gcd b : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [hcast, hbez]
    ring
