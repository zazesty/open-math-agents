import OMAStatements.S_mo_83004

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e ha hb he
  constructor
  · intro hne
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hev : ∀ᶠ n in atTop, (e n : ℝ) < |x - y| / 4 :=
      he.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with n hn
    have h1 := ha n
    have h2 := hb n
    have htri : |x - y| ≤ |x - (a n : ℝ)| + |(a n : ℝ) - (b n : ℝ)| + |(b n : ℝ) - y| := by
      calc |x - y| = |(x - (a n : ℝ)) + ((a n : ℝ) - (b n : ℝ)) + ((b n : ℝ) - y)| := by ring_nf
        _ ≤ |(x - (a n : ℝ)) + ((a n : ℝ) - (b n : ℝ))| + |(b n : ℝ) - y| := abs_add_le _ _
        _ ≤ |x - (a n : ℝ)| + |(a n : ℝ) - (b n : ℝ)| + |(b n : ℝ) - y| := by
          linarith [abs_add_le (x - (a n : ℝ)) ((a n : ℝ) - (b n : ℝ))]
    rw [abs_sub_comm (b n : ℝ) y] at htri
    have hreal : (2 : ℝ) * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by linarith
    have hq : ((2 * e n : ℚ) : ℝ) < ((|a n - b n| : ℚ) : ℝ) := by
      push_cast
      exact hreal
    exact_mod_cast hq
  · intro hev hxy
    subst hxy
    obtain ⟨n, hn⟩ := hev.exists
    have hreal : (2 : ℝ) * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      have : ((2 * e n : ℚ) : ℝ) < ((|a n - b n| : ℚ) : ℝ) := by exact_mod_cast hn
      push_cast at this
      exact this
    have htri : |(a n : ℝ) - (b n : ℝ)| ≤ |(a n : ℝ) - x| + |x - (b n : ℝ)| := by
      calc |(a n : ℝ) - (b n : ℝ)| = |((a n : ℝ) - x) + (x - (b n : ℝ))| := by ring_nf
        _ ≤ |(a n : ℝ) - x| + |x - (b n : ℝ)| := abs_add_le _ _
    rw [abs_sub_comm (a n : ℝ) x] at htri
    linarith [ha n, hb n]
