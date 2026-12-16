import OMAStatements.S_mo_496439

open OMA.S_mo_496439 NumberField

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hdeg p hp q hq hover hram hdvd
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP_prime : P.IsPrime := by
    rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  have hP_ne_bot : P ≠ ⊥ := by
    intro h
    have hmem : (p : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span (Set.mem_singleton (p : ℤ))
    simp only [Ideal.mem_bot, Nat.cast_eq_zero] at hmem
    exact hp.ne_zero hmem
  have : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
  have : q.IsPrime := hq
  have : q.LiesOver P := hover
  have hle : q.ramificationIdx ℤ ≤ Module.finrank ℚ K := by
    classical
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (p := P) (S := 𝓞 K)
    have hq_mem : (⟨q, ⟨hq, hover⟩⟩ : P.primesOver (𝓞 K)) ∈ (Finset.univ : Finset (P.primesOver (𝓞 K))) :=
      Finset.mem_univ _
    have hterm : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤
        ∑ r : P.primesOver (𝓞 K), r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ :=
      Finset.single_le_sum (f := fun r : P.primesOver (𝓞 K) => r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ)
        (fun _ _ => Nat.zero_le _) hq_mem
    have hinertia : 0 < q.inertiaDeg ℤ := q.inertiaDeg_pos ℤ
    have hrank : Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K
    calc
      q.ramificationIdx ℤ ≤ q.ramificationIdx ℤ * q.inertiaDeg ℤ := Nat.le_mul_of_pos_right _ hinertia
      _ ≤ Module.finrank ℤ (𝓞 K) := hsum ▸ hterm
      _ = Module.finrank ℚ K := hrank
  rw [hdeg] at hle
  have hple : p ≤ q.ramificationIdx ℤ := Nat.le_of_dvd (by omega) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : p ≤ 4 := le_trans hple hle
  interval_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hp (by decide)
