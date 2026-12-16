import OMAStatements.S_mo_414360

theorem OMA.solution : type_of% @OMA.S_mo_414360.main := by
  intro R _ _ hu
  have hneg1 : (-1 : R) = 1 := by
    let u : Rˣ := ⟨-1, -1, by simp, by simp⟩
    have := hu u
    exact congrArg Units.val this
  have h2 : (2 : R) = 0 := by
    have : (1 : R) + 1 = 0 := by
      calc (1 : R) + 1 = 1 + (-1) := by rw [hneg1]
        _ = 0 := add_neg_cancel 1
    simpa [one_add_one_eq_two] using this
  constructor
  · refine ⟨fun n => ?_⟩
    constructor
    · intro hn
      by_contra hndvd
      have hmod : n % 2 = 1 := by omega
      have hq : n = 2 * (n / 2) + 1 := by omega
      rw [hq] at hn
      push_cast at hn
      rw [h2, zero_mul, zero_add] at hn
      exact one_ne_zero hn
    · rintro ⟨k, rfl⟩
      push_cast
      rw [h2, zero_mul]
  · have hleft_inv : ∀ a ∈ Ideal.jacobson (⊥ : Ideal R), ∃ y : R, y * (1 + a) = 1 := by
      intro a ha
      have htop : Ideal.span ({1 + a} : Set R) = ⊤ := by
        by_contra hne
        obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
        have haM : a ∈ M := by
          have : Ideal.jacobson (⊥ : Ideal R) ≤ M :=
            sInf_le ⟨bot_le, hMmax⟩
          exact this ha
        have h1aM : 1 + a ∈ M := hle (Ideal.subset_span (Set.mem_singleton _))
        have h1M : (1 : R) ∈ M := by
          have := M.sub_mem h1aM haM
          simpa using this
        exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
      have h1 : (1 : R) ∈ Ideal.span ({1 + a} : Set R) := by rw [htop]; trivial
      rcases Submodule.mem_span_singleton.mp h1 with ⟨y, hy⟩
      exact ⟨y, hy⟩
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨y, hy⟩ := hleft_inv x hx
    have hyx : -(y * x) ∈ Ideal.jacobson (⊥ : Ideal R) :=
      (Ideal.jacobson (⊥ : Ideal R)).neg_mem ((Ideal.jacobson (⊥ : Ideal R)).mul_mem_left y hx)
    have hy_eq : y = 1 + -(y * x) := by
      have : y + y * x = 1 := by simpa [mul_add] using hy
      calc y = (y + y * x) + -(y * x) := by abel
        _ = 1 + -(y * x) := by rw [this]
    obtain ⟨z, hz⟩ := hleft_inv (-(y * x)) hyx
    rw [← hy_eq] at hz
    have hzx : z = 1 + x := by
      calc z = z * 1 := (mul_one z).symm
        _ = z * (y * (1 + x)) := by rw [hy]
        _ = (z * y) * (1 + x) := (mul_assoc z y (1 + x)).symm
        _ = 1 + x := by rw [hz, one_mul]
    rw [hzx] at hz
    let u : Rˣ := ⟨1 + x, y, hz, hy⟩
    have hu1 : (1 + x : R) = 1 := congrArg Units.val (hu u)
    have hx0 : x = 0 := by
      have := congrArg (· - 1) hu1
      simpa using this
    exact hx0
