import OMAStatements.S_arxiv_2609_02346

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02346.main := by
  intro n
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, by omega, hprime⟩
