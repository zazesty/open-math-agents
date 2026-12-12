import OMAStatements.S_mo_249345

open OMA.S_mo_249345

private def σ1 : Fin 6 → Fin 3 := ![0, 1, 1, 2, 2, 2]
private def σ2 : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]

private lemma h1 : makespan σ1 = 18 := by decide +kernel
private lemma h2 : ∀ σ : Fin 6 → Fin 3, 18 ≤ makespan σ := by decide +kernel
private lemma h3 : ∀ τ : Fin 6 → Fin 3, sumsq σ2 ≤ sumsq τ := by decide +kernel
private lemma h4 : makespan σ2 = 19 := by decide +kernel
private lemma h5 : ∀ τ : Fin 6 → Fin 3, sumsq τ = sumsq σ2 → makespan τ ≤ 19 := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_249345.main :=
  ⟨⟨σ1, h1⟩, h2, ⟨σ2, h3, h4, h5⟩⟩
