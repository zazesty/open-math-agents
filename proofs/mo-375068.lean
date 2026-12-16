import OMAStatements.S_mo_375068

open OMA.S_mo_375068

theorem OMA.solution : type_of% @OMA.S_mo_375068.main := by
  intro C X X' tX tX' hX hX'
  obtain ⟨e1⟩ := hX.2 X' tX' hX'.1
  obtain ⟨e2⟩ := hX'.2 X tX hX.1
  exact ⟨e1.symm.trans ((Homeomorph.prodComm X X').trans e2)⟩
