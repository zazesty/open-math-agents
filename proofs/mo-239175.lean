import OMAStatements.S_mo_239175

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have hev := congrArg (Polynomial.eval 2) h
  norm_num at hev
