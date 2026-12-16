import OMAStatements.S_mo_320464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hirr
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  have hdx : Polynomial.X - Polynomial.C x ∣ p := Polynomial.dvd_iff_isRoot.mpr hx.2
  rcases hdx with ⟨q, hq⟩
  have hnu : ¬ IsUnit (Polynomial.X - Polynomial.C x) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    omega
  rcases hirr.isUnit_or_isUnit hq with hu | hqu
  · exact absurd hu hnu
  · rw [Polynomial.isUnit_iff] at hqu
    rcases hqu with ⟨c, hc, rfl⟩
    have hy0 : Polynomial.eval y ((Polynomial.X - Polynomial.C x) * Polynomial.C c) = 0 := by
      rw [← hq]; exact hy.2
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hy0
    have hc0 : c ≠ 0 := hc.ne_zero
    rcases mul_eq_zero.mp hy0 with hsub | hc'
    · omega
    · exact absurd hc' hc0
