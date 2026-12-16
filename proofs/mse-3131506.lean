import OMAStatements.S_mse_3131506

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hab
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    by_cases hle : a ≤ b
    · refine ⟨b, hb, by omega, by omega, ?_⟩
      intro hnp
      by_contra h
      have hbn : b = n := by omega
      exact hnp (hbn ▸ hb)
    · refine ⟨a, ha, by omega, by omega, ?_⟩
      intro hnp
      by_contra h
      have han : a = n := by omega
      exact hnp (han ▸ ha)
  · intro n p q r hn hnp hp1 hr1 hr2 hrp hgap
    have hqr : q ≤ r := by
      by_contra hlt
      push Not at hlt
      exact hgap r (by omega) hlt hrp
    have hq_lt : q < (n + 2) ^ 2 := lt_of_le_of_lt hqr hr2
    have hn2_pos : 0 < n ^ 2 := by positivity
    calc q * n ^ 2 < (n + 2) ^ 2 * n ^ 2 := Nat.mul_lt_mul_of_pos_right hq_lt hn2_pos
      _ = n ^ 2 * (n + 2) ^ 2 := by ring
      _ ≤ p * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hnp
