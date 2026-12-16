import OMAStatements.S_mo_160530

open OMA.S_mo_160530
local instance {m n : ℕ} (M : Fin m → Fin n → Bool) : Decidable (Ortho M) := by
  unfold Ortho; infer_instance


private lemma sgn_xor_mul (a b : Bool) : sgn (a == b) = sgn a * sgn b := by
  cases a <;> cases b <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  constructor
  · refine ⟨![![true, true, true, true],
              ![true, true, false, false],
              ![true, false, true, false],
              ![true, false, false, true]], by decide +kernel, by decide +kernel⟩
  · intro m hm
    rcases hm with ⟨M, hM, hno⟩
    by_contra hlt; push Not at hlt
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · exact hno ⟨fun _ => true, fun i => Fin.elim0 i⟩
    · have : ∀ M : Fin 1 → Fin 4 → Bool, ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by decide +kernel
      exact hno (this M)
    · have : ∀ M : Fin 2 → Fin 4 → Bool, Ortho M → ∃ r : Fin 4 → Bool, ∀ i, dot r (M i) = 0 := by decide +kernel
      exact hno (this M hM)
    · refine hno ⟨fun k => ((M 0 k == M 1 k) == M 2 k), fun i => ?_⟩
      fin_cases i
      · have h12 : dot (M 1) (M 2) = 0 := hM 1 2 (by decide)
        unfold dot at h12 ⊢; convert h12 using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sgn_xor_mul, sgn_xor_mul]
        change sgn (M 0 k) * sgn (M 1 k) * sgn (M 2 k) * sgn (M 0 k) = sgn (M 1 k) * sgn (M 2 k)
        cases M 0 k <;> cases M 1 k <;> cases M 2 k <;> rfl
      · have h02 : dot (M 0) (M 2) = 0 := hM 0 2 (by decide)
        unfold dot at h02 ⊢; convert h02 using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sgn_xor_mul, sgn_xor_mul]
        change sgn (M 0 k) * sgn (M 1 k) * sgn (M 2 k) * sgn (M 1 k) = sgn (M 0 k) * sgn (M 2 k)
        cases M 0 k <;> cases M 1 k <;> cases M 2 k <;> rfl
      · have h01 : dot (M 0) (M 1) = 0 := hM 0 1 (by decide)
        unfold dot at h01 ⊢; convert h01 using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sgn_xor_mul, sgn_xor_mul]
        change sgn (M 0 k) * sgn (M 1 k) * sgn (M 2 k) * sgn (M 2 k) = sgn (M 0 k) * sgn (M 1 k)
        cases M 0 k <;> cases M 1 k <;> cases M 2 k <;> rfl
