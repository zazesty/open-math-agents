import OMAStatements.S_mo_117562

open OMA.S_mo_117562

local instance (n : ℕ) (s t : Equiv.Perm (Fin n)) : Decidable (Adj n s t) := by
  unfold Adj
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_117562.main := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
