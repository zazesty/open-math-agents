import OMAStatements.S_mo_375068

open OMA.S_mo_375068

theorem OMA.solution : type_of% @OMA.S_mo_375068.main := by
  intro C X X' tX tX' hX hX'
  obtain ⟨h1⟩ := hX.2 X' tX' hX'.1
  obtain ⟨h2⟩ := hX'.2 X tX hX.1
  exact ⟨(h1.symm.trans (Homeomorph.prodComm X X')).trans h2⟩
