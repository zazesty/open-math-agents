import OMAStatements.S_mo_250617

open OMA.S_mo_250617

private lemma card_cyc_1 :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 1) => cyc π = 1)).card = 1 ∧
    ∀ π : Equiv.Perm (Fin 1), cyc π = 1 := by decide +kernel

private lemma card_cyc_2 :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 2) => cyc π = 1)).card = 1 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 2) => cyc π = 2)).card = 1 ∧
    ∀ π : Equiv.Perm (Fin 2), cyc π ∈ Finset.Icc 1 2 := by decide +kernel

private lemma card_cyc_3 :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 3) => cyc π = 1)).card = 2 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 3) => cyc π = 2)).card = 3 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 3) => cyc π = 3)).card = 1 ∧
    ∀ π : Equiv.Perm (Fin 3), cyc π ∈ Finset.Icc 1 3 := by decide +kernel

private lemma card_cyc_4 :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => cyc π = 1)).card = 6 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => cyc π = 2)).card = 11 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => cyc π = 3)).card = 6 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => cyc π = 4)).card = 1 ∧
    ∀ π : Equiv.Perm (Fin 4), cyc π ∈ Finset.Icc 1 4 := by decide +kernel

private lemma card_cyc_5 :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => cyc π = 1)).card = 24 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => cyc π = 2)).card = 50 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => cyc π = 3)).card = 35 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => cyc π = 4)).card = 10 ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => cyc π = 5)).card = 1 ∧
    ∀ π : Equiv.Perm (Fin 5), cyc π ∈ Finset.Icc 1 5 := by decide +kernel

private lemma sum_cyc_eq {k : ℕ} (hmem : ∀ π : Equiv.Perm (Fin k), cyc π ∈ Finset.Icc 1 k) (n : ℕ) :
    ∑ π : Equiv.Perm (Fin k), n ^ cyc π =
      ∑ j ∈ Finset.Icc 1 k, (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => cyc π = j)).card * n ^ j := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun π _ => hmem π)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2])]
  simp [Finset.sum_const, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_250617.main := by
  intro k hk1 hk5 n
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  interval_cases k
  · simp [card_cyc_1.2, Nat.descFactorial_one]
  · rw [sum_cyc_eq card_cyc_2.2.2, show Finset.Icc 1 2 = {1, 2} by decide]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true, card_cyc_2.1, card_cyc_2.2.1,
      Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show n + 2 - 1 - 1 = n by omega, show n + 2 - 1 - 0 = n + 1 by omega]
    ring
  · rw [sum_cyc_eq card_cyc_3.2.2.2, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      or_self, Nat.reduceEqDiff, not_false_eq_true, card_cyc_3.1, card_cyc_3.2.1, card_cyc_3.2.2.1,
      Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show n + 3 - 1 - 2 = n by omega, show n + 3 - 1 - 1 = n + 1 by omega,
      show n + 3 - 1 - 0 = n + 2 by omega]
    ring
  · rw [sum_cyc_eq card_cyc_4.2.2.2.2, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      or_self, Nat.reduceEqDiff, not_false_eq_true, card_cyc_4.1, card_cyc_4.2.1, card_cyc_4.2.2.1,
      card_cyc_4.2.2.2.1, Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show n + 4 - 1 - 3 = n by omega, show n + 4 - 1 - 2 = n + 1 by omega,
      show n + 4 - 1 - 1 = n + 2 by omega, show n + 4 - 1 - 0 = n + 3 by omega]
    ring
  · rw [sum_cyc_eq card_cyc_5.2.2.2.2.2, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      or_self, Nat.reduceEqDiff, not_false_eq_true, card_cyc_5.1, card_cyc_5.2.1, card_cyc_5.2.2.1,
      card_cyc_5.2.2.2.1, card_cyc_5.2.2.2.2.1, Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show n + 5 - 1 - 4 = n by omega, show n + 5 - 1 - 3 = n + 1 by omega,
      show n + 5 - 1 - 2 = n + 2 by omega, show n + 5 - 1 - 1 = n + 3 by omega,
      show n + 5 - 1 - 0 = n + 4 by omega]
    ring
