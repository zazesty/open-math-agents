import OMAStatements.S_mo_291012

open OMA.S_mo_291012

private def reps : Fin 13 → Fin 2 → Fin 3 → Fin 2
  | 0  => ![![0, 0, 0], ![0, 0, 0]]
  | 1  => ![![0, 0, 0], ![0, 0, 1]]
  | 2  => ![![0, 0, 0], ![0, 1, 1]]
  | 3  => ![![0, 0, 0], ![1, 1, 1]]
  | 4  => ![![0, 0, 1], ![0, 0, 1]]
  | 5  => ![![0, 0, 1], ![0, 1, 0]]
  | 6  => ![![0, 0, 1], ![0, 1, 1]]
  | 7  => ![![0, 0, 1], ![1, 1, 0]]
  | 8  => ![![0, 0, 1], ![1, 1, 1]]
  | 9  => ![![0, 1, 1], ![0, 1, 1]]
  | 10 => ![![0, 1, 1], ![1, 0, 1]]
  | 11 => ![![0, 1, 1], ![1, 1, 1]]
  | 12 => ![![1, 1, 1], ![1, 1, 1]]

private def s2List : List (Equiv.Perm (Fin 2)) := [1, Equiv.swap 0 1]

private def s3List : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
   Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

private lemma mem_s2 (σ : Equiv.Perm (Fin 2)) : σ ∈ s2List := by
  revert σ; decide +kernel

private lemma mem_s3 (τ : Equiv.Perm (Fin 3)) : τ ∈ s3List := by
  revert τ; decide +kernel

private def eqGrid (f g : Fin 2 → Fin 3 → Fin 2) : Bool :=
  s2List.any fun σ =>
    s3List.any fun τ =>
      g (σ 0) (τ 0) == f 0 0 && g (σ 0) (τ 1) == f 0 1 && g (σ 0) (τ 2) == f 0 2 &&
      g (σ 1) (τ 0) == f 1 0 && g (σ 1) (τ 1) == f 1 1 && g (σ 1) (τ 2) == f 1 2

private lemma eqGrid_iff (f g : Fin 2 → Fin 3 → Fin 2) :
    eqGrid f g = true ↔ (gridSetoid 2 3 2).r f g := by
  simp only [eqGrid, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨σ, _, τ, _, ⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩⟩
    refine ⟨σ, τ, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> assumption
  · rintro ⟨σ, τ, h⟩
    exact ⟨σ, mem_s2 σ, τ, mem_s3 τ,
      ⟨⟨⟨⟨⟨h 0 0, h 0 1⟩, h 0 2⟩, h 1 0⟩, h 1 1⟩, h 1 2⟩⟩

private lemma reps_inj : ∀ i j : Fin 13, eqGrid (reps i) (reps j) = true → i = j := by
  decide +kernel

private lemma reps_surj_flat : ∀ a b c d e f : Fin 2,
    ∃ i : Fin 13, eqGrid (reps i) ![![a, b, c], ![d, e, f]] = true := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_291012.main := by
  refine ⟨?_, by norm_num⟩
  let q : Fin 13 → Quotient (gridSetoid 2 3 2) := fun i => Quotient.mk _ (reps i)
  have hinj : Function.Injective q := fun i j hij =>
    reps_inj i j ((eqGrid_iff _ _).mpr (Quotient.exact hij))
  have hsurj : Function.Surjective q := by
    intro x
    induction x using Quotient.inductionOn with
    | _ f =>
      have hf : f = ![![f 0 0, f 0 1, f 0 2], ![f 1 0, f 1 1, f 1 2]] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      obtain ⟨i, hi⟩ := reps_surj_flat (f 0 0) (f 0 1) (f 0 2) (f 1 0) (f 1 1) (f 1 2)
      rw [← hf] at hi
      exact ⟨i, Quotient.sound ((eqGrid_iff _ _).mp hi)⟩
  have heq : Nat.card (Fin 13) = Nat.card (Quotient (gridSetoid 2 3 2)) :=
    Nat.card_congr (Equiv.ofBijective q ⟨hinj, hsurj⟩)
  rw [← heq]; simp
