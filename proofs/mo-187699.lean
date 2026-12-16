import OMAStatements.S_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => (Nat.dvd_prime hp).mp hd, ?_⟩
  intro a b
  constructor
  · intro h
    have hp2 : 2 ≤ p := hp.two_le
    rcases b with _ | _ | b
    · left; omega
    · right; omega
    · exfalso; nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring
