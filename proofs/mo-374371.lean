import OMAStatements.S_mo_374371
import Mathlib.RingTheory.Polynomial.Vieta

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  intro n x
  constructor
  · intro h i
    by_contra hxi
    push Not at hxi
    have ht : 0 < -x i := by linarith
    let m : Multiset ℝ := Finset.univ.val.map x
    have hcard : m.card = n := by
      simp [m]
    let p : ℝ[X] := (m.map (fun r => X + C r)).prod
    have hprod_eval : p.eval (-x i) = 0 := by
      simp only [p, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_add, eval_X, eval_C]
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      refine ⟨x i, ?_, by ring⟩
      simp [m]
    have hcoeff : ∀ j ≤ n, p.coeff (n - j) = m.esymm j := by
      intro j hj
      have h1 := Multiset.prod_X_add_C_coeff m (k := n - j)
      have : m.card - (n - j) = j := by omega
      rw [this] at h1
      exact h1 (by omega)
    have hdeg : p.natDegree ≤ n := by
      calc p.natDegree ≤ ((m.map (fun r => X + C r)).map Polynomial.natDegree).sum :=
            Polynomial.natDegree_multiset_prod_le _
        _ = (m.map (fun _ => 1)).sum := by
            congr 1
            rw [Multiset.map_map]
            apply Multiset.map_congr rfl
            intro r _
            exact Polynomial.natDegree_X_add_C r
        _ = m.card := by simp
        _ = n := hcard
    have heval : p.eval (-x i) = ∑ k ∈ Finset.range (n + 1), p.coeff k * (-x i) ^ k := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    have hpos : 0 < ∑ k ∈ Finset.range (n + 1), p.coeff k * (-x i) ^ k := by
      rw [Finset.sum_range_succ]
      have htop : p.coeff n * (-x i) ^ n = (-x i) ^ n := by
        have h0 := hcoeff 0 (Nat.zero_le n)
        have hes0 : m.esymm 0 = 1 := by simp [Multiset.esymm]
        rw [Nat.sub_zero, hes0] at h0
        rw [h0, one_mul]
      have htop_pos : 0 < (-x i) ^ n := pow_pos ht n
      have hrest : 0 ≤ ∑ k ∈ Finset.range n, p.coeff k * (-x i) ^ k := by
        apply Finset.sum_nonneg
        intro k hk
        rw [Finset.mem_range] at hk
        have hkn : n - (n - k) = k := by omega
        have hc := hcoeff (n - k) (by omega)
        rw [hkn] at hc
        rw [hc]
        exact mul_nonneg (h (n - k) (by omega) (by omega)) (pow_nonneg (le_of_lt ht) k)
      linarith
    linarith
  · intro hx j _ _
    rw [Multiset.esymm]
    apply Multiset.sum_nonneg
    intro a ha
    rw [Multiset.mem_map] at ha
    rcases ha with ⟨s, hs, rfl⟩
    apply Multiset.prod_nonneg
    intro r hr
    have hr' : r ∈ Finset.univ.val.map x := Multiset.mem_of_le (Multiset.mem_powersetCard.mp hs).1 hr
    rw [Multiset.mem_map] at hr'
    rcases hr' with ⟨i, _, rfl⟩
    exact hx i
