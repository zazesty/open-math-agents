import OMAStatements.S_mo_212540
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hzero hpos
  set S : Set ℝ := {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)}
  have hmem : ∀ ε > 0, ∃ t ∈ S, t < ε := by
    intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := hzero ε hε
    obtain ⟨s, hs, hws⟩ := hpos t ht0
    have hbdd : BddAbove (w '' Set.Icc (0 : ℝ) t) :=
      (isCompact_Icc.image hw).bddAbove
    have hsup : 0 < sSup (w '' Set.Icc (0 : ℝ) t) :=
      lt_of_lt_of_le hws (le_csSup hbdd ⟨s, hs, rfl⟩)
    refine ⟨t, ⟨ht0, ?_⟩, htε⟩
    simp [hwt, hsup]
  have hne : S.Nonempty := by
    obtain ⟨t, ht, _⟩ := hmem 1 one_pos
    exact ⟨t, ht⟩
  have hlb : ∀ t ∈ S, (0 : ℝ) ≤ t := fun t ht => ht.1.le
  have hge : 0 ≤ sInf S := le_csInf hne hlb
  have hle : sInf S ≤ 0 := by
    by_contra hgt
    push_neg at hgt
    obtain ⟨t, htS, htlt⟩ := hmem (sInf S) hgt
    have := csInf_le ⟨0, hlb⟩ htS
    linarith
  linarith
