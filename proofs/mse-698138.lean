import OMAStatements.S_mse_698138

private lemma not_prime_of_mul_ge2 {n u v : ℤ} (hu : 2 ≤ u) (hv : 2 ≤ v) (h : n = u * v) :
    ¬ Prime n := by
  intro hp
  have h1 : n ∣ u * v := by rw [h]
  rcases hp.dvd_or_dvd h1 with hdu | hdv
  · rcases hdu with ⟨c, hc⟩
    rw [h] at hc
    have hvc : v * c = 1 := by nlinarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hvc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  · rcases hdv with ⟨c, hc⟩
    rw [h] at hc
    have huc : u * c = 1 := by nlinarith
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp huc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨hp1, hp2⟩ ⟨a, b, ha, hb, hcase⟩
    rcases hcase with rfl | rfl | rfl | rfl
    · exact not_prime_of_mul_ge2 (u := 6*a+1) (v := 6*b+1) (by omega) (by omega) (by ring) hp2
    · exact not_prime_of_mul_ge2 (u := 6*a-1) (v := 6*b-1) (by omega) (by omega) (by ring) hp2
    · exact not_prime_of_mul_ge2 (u := 6*a-1) (v := 6*b+1) (by omega) (by omega) (by ring) hp1
    · exact not_prime_of_mul_ge2 (u := 6*a+1) (v := 6*b-1) (by omega) (by omega) (by ring) hp1
  · intro hnot
    by_contra hnp
    have hfactor : ∀ m : ℤ, 5 ≤ m → ¬ Prime m →
        ∃ u v : ℤ, 2 ≤ u ∧ 2 ≤ v ∧ m = u * v := by
      intro m hm hnpm
      have hnotnat : ¬ m.natAbs.Prime := by
        intro hnat
        exact hnpm (Int.prime_iff_natAbs_prime.mpr hnat)
      have hex := Nat.exists_dvd_of_not_prime2 (by omega) hnotnat
      rcases hex with ⟨d, hdvd, hd2, hdlt⟩
      rcases hdvd with ⟨e, he⟩
      refine ⟨(d : ℤ), (e : ℤ), by omega, ?_, ?_⟩
      · have : 2 ≤ e := by nlinarith
        omega
      · have hm_eq : m = (m.natAbs : ℤ) := by omega
        rw [hm_eq, he]
        push_cast
        rfl
    have hmod : ∀ u : ℤ, 2 ≤ u → u % 2 ≠ 0 → u % 3 ≠ 0 →
        (∃ a : ℤ, 0 < a ∧ u = 6 * a + 1) ∨ (∃ a : ℤ, 0 < a ∧ u = 6 * a - 1) := by
      intro u hu h2 h3
      have hrem : u % 6 = 1 ∨ u % 6 = 5 := by omega
      rcases hrem with h1 | h5
      · left; exact ⟨u / 6, by omega, by omega⟩
      · right; exact ⟨u / 6 + 1, by omega, by omega⟩
    have hcases : ¬ Prime (6 * k - 1) ∨ ¬ Prime (6 * k + 1) := by tauto
    rcases hcases with h1 | h2
    · rcases hfactor (6 * k - 1) (by omega) h1 with ⟨u, v, hu, hv, huv⟩
      have hu2 : u % 2 ≠ 0 := by
        intro h; have : (6 * k - 1) % 2 = 0 := by rw [huv, Int.mul_emod, h]; simp
        omega
      have hu3 : u % 3 ≠ 0 := by
        intro h; have : (6 * k - 1) % 3 = 0 := by rw [huv, Int.mul_emod, h]; simp
        omega
      have hv2 : v % 2 ≠ 0 := by
        intro h; have : (6 * k - 1) % 2 = 0 := by rw [huv, Int.mul_emod, h]; simp
        omega
      have hv3 : v % 3 ≠ 0 := by
        intro h; have : (6 * k - 1) % 3 = 0 := by rw [huv, Int.mul_emod, h]; simp
        omega
      rcases hmod u hu hu2 hu3 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases hmod v hv hv2 hv3 with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · have : (6 * k - 1) % 6 = 1 := by
          rw [huv]; have : (6 * a + 1) * (6 * b + 1) = 6 * (6 * a * b + a + b) + 1 := by ring
          rw [this]; omega
        omega
      · exact hnot ⟨a, b, ha, hb, Or.inr (Or.inr (Or.inr (by linarith)))⟩
      · exact hnot ⟨a, b, ha, hb, Or.inr (Or.inr (Or.inl (by linarith)))⟩
      · have : (6 * k - 1) % 6 = 1 := by
          rw [huv]; have : (6 * a - 1) * (6 * b - 1) = 6 * (6 * a * b - a - b) + 1 := by ring
          rw [this]; omega
        omega
    · rcases hfactor (6 * k + 1) (by omega) h2 with ⟨u, v, hu, hv, huv⟩
      have hu2 : u % 2 ≠ 0 := by
        intro h; have : (6 * k + 1) % 2 = 0 := by rw [huv, Int.mul_emod, h]; simp
        omega
      have hu3 : u % 3 ≠ 0 := by
        intro h; have : (6 * k + 1) % 3 = 0 := by rw [huv, Int.mul_emod, h]; simp
        omega
      have hv2 : v % 2 ≠ 0 := by
        intro h; have : (6 * k + 1) % 2 = 0 := by rw [huv, Int.mul_emod, h]; simp
        omega
      have hv3 : v % 3 ≠ 0 := by
        intro h; have : (6 * k + 1) % 3 = 0 := by rw [huv, Int.mul_emod, h]; simp
        omega
      rcases hmod u hu hu2 hu3 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases hmod v hv hv2 hv3 with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact hnot ⟨a, b, ha, hb, Or.inl (by linarith)⟩
      · have : (6 * k + 1) % 6 = 5 := by
          rw [huv]; have : (6 * a + 1) * (6 * b - 1) = 6 * (6 * a * b - a + b) - 1 := by ring
          rw [this]; omega
        omega
      · have : (6 * k + 1) % 6 = 5 := by
          rw [huv]; have : (6 * a - 1) * (6 * b + 1) = 6 * (6 * a * b + a - b) - 1 := by ring
          rw [this]; omega
        omega
      · exact hnot ⟨a, b, ha, hb, Or.inr (Or.inl (by linarith))⟩
