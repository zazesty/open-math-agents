import OMAStatements.S_mo_236806

private lemma prod_eq {K : Type*} [Field K] [CharZero K] (N : ℕ) (z : K) :
    ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) =
      1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)) := by
  have hrange : ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j) =
      (1 / 2 : K) * ∏ j ∈ Finset.Icc 1 N, (1 - (1 / 2 : K) * z ^ j) := by
    rw [add_comm 1 N, Finset.prod_range_succ']
    simp only [pow_zero, mul_one]
    have hhalf : (1 : K) - 1 / 2 = 1 / 2 := by ring
    rw [hhalf, mul_comm]
    congr 1
    refine Finset.prod_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Icc]; omega
    · intro x₁ _ x₂ _ h; omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x _; rfl
  rw [hrange]
  have hpow : (2 : K) ^ (1 + N) * (1 / 2 : K) = 2 ^ N := by
    rw [pow_add, pow_one]
    ring
  rw [← mul_assoc, hpow]
  have hcard : (Finset.Icc 1 N).card = N := by simp
  have h2N : (2 : K) ^ N = ∏ _t ∈ Finset.Icc 1 N, (2 : K) := by
    rw [Finset.prod_const, hcard]
  rw [h2N, ← Finset.prod_mul_distrib]
  have hterm : ∀ t ∈ Finset.Icc 1 N, (2 : K) * (1 - (1 / 2 : K) * z ^ t) = 2 - z ^ t := by
    intro t _; ring
  rw [Finset.prod_congr rfl hterm]
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  constructor
  · intro z
    exact prod_eq N z
  · intro k
    congr 1
    funext z
    exact prod_eq N z
