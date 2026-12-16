import OMAStatements.S_mo_311345

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_311345.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold OMA.S_mo_311345.P; simp [Finset.sum_range_succ, Nat.choose, map_ofNat]; try ring)
