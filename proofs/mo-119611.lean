import OMAStatements.S_mo_119611

open OMA.S_mo_119611
open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  have hall : ∀ n ∈ Finset.Icc 1 300,
      (σ 1 (σ 1 n - n) = n ↔ (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128)) := by
    decide +kernel
  intro n h0 h300
  exact hall n (Finset.mem_Icc.mpr ⟨h0, h300⟩)
