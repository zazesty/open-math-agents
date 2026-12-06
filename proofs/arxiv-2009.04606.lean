import OMAStatements.S_arxiv_2009_04606

open scoped ENat SimpleGraph
open OMA.S_arxiv_2009_04606

private lemma turanGraph_colorable (n k : ℕ) (hk : 0 < k) :
    (SimpleGraph.turanGraph n k).Colorable k := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin n => ⟨v.val % k, Nat.mod_lt _ hk⟩) ?_⟩
  intro v w hvw hEq
  have hmod : v.val % k = w.val % k := congr_arg Fin.val hEq
  exact (SimpleGraph.turanGraph_adj.mp hvw) hmod

private lemma admissible_iff (F : Set FiniteGraph) (k : ℕ) (hk : 0 < k) :
    admissible F k ↔ ∀ H ∈ F, (k : ℕ∞) < H.2.chromaticNumber := by
  constructor
  · intro hadm H hHF
    by_contra hle
    push Not at hle
    have hcol : H.2.Colorable k := by
      have hne : H.2.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hle
      have hfin : H.2.Colorable H.2.chromaticNumber.toNat := SimpleGraph.colorable_of_chromaticNumber_ne_top hne
      have hle_nat : H.2.chromaticNumber.toNat ≤ k := ENat.toNat_le_of_le_coe hle
      exact hfin.mono hle_nat
    obtain ⟨c⟩ := hcol
    obtain ⟨G, ⟨fTG⟩, hnoH⟩ := hadm (k * H.1)
    let f : H.2 →g SimpleGraph.turanGraph (k * H.1) k := {
      toFun := fun v => ⟨k * v.val + (c v).val, by
        have hv : v.val < H.1 := v.isLt
        have hc : (c v).val < k := (c v).isLt
        nlinarith⟩
      map_rel' := by
        intro v w hvw
        rw [SimpleGraph.turanGraph_adj]
        have hne : (c v).val ≠ (c w).val := fun h => c.valid hvw (Fin.ext h)
        have h1 : (k * v.val + (c v).val) % k = (c v).val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (c v).isLt]
        have h2 : (k * w.val + (c w).val) % k = (c w).val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (c w).isLt]
        dsimp only
        rw [h1, h2]
        exact hne
    }
    have hf_inj : Function.Injective f := fun v₁ v₂ h => by
      have hval : k * v₁.val + (c v₁).val = k * v₂.val + (c v₂).val := congr_arg Fin.val h
      have hc1 : (c v₁).val < k := (c v₁).isLt
      have hc2 : (c v₂).val < k := (c v₂).isLt
      have hdiv : (k * v₁.val + (c v₁).val) / k = (k * v₂.val + (c v₂).val) / k := by rw [hval]
      rw [Nat.mul_add_div hk, Nat.mul_add_div hk, Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2,
        add_zero, add_zero] at hdiv
      exact Fin.ext hdiv
    exact hnoH H hHF ⟨fTG.comp ⟨f, hf_inj⟩⟩
  · intro hlt n
    refine ⟨SimpleGraph.turanGraph n k, ⟨SimpleGraph.Copy.id _⟩, fun H hHF hcopy => ?_⟩
    obtain ⟨f⟩ := hcopy
    obtain ⟨c⟩ := turanGraph_colorable n k hk
    have hcol : H.2.Colorable k := ⟨c.comp f.toHom⟩
    have hle : H.2.chromaticNumber ≤ k := hcol.chromaticNumber_le
    exact not_le_of_gt (hlt H hHF) hle

private lemma admissible_iff_lt_sInf (F : Set FiniteGraph) (k : ℕ) (hk : 0 < k) :
    admissible F k ↔ (k : ℕ∞) < sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) := by
  rw [admissible_iff F k hk]
  constructor
  · intro h
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) := by
      apply le_sInf
      rintro _ ⟨H, hHF, rfl⟩
      exact Order.add_one_le_of_lt (h H hHF)
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hle
  · intro h H hHF
    exact lt_of_lt_of_le h (sInf_le ⟨H, hHF, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  unfold abstractChromatic
  set M : ℕ∞ := sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) with hM_def
  set S : Set ℕ∞ := {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k}
  cases hM : M with
  | top =>
    have hS : sSup S = ⊤ := by
      by_contra hne
      cases hEq : sSup S with
      | top => exact hne hEq
      | coe m =>
        have hmem : ((m + 1 : ℕ) : ℕ∞) ∈ S := by
          refine Or.inr ⟨m + 1, Nat.succ_pos m, rfl, (admissible_iff_lt_sInf F (m + 1) (Nat.succ_pos m)).mpr ?_⟩
          rw [← hM_def, hM]; exact WithTop.coe_lt_top _
        have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hEq ▸ le_sSup hmem
        have : m + 1 ≤ m := by exact_mod_cast hle
        omega
    rw [hS]
    simp
  | coe m =>
    by_cases hm : m ≤ 1
    · have hS : sSup S = 0 := by
        apply le_antisymm
        · apply sSup_le
          rintro r (rfl | ⟨k, hk, rfl, hadm⟩)
          · exact le_rfl
          · have hlt := (admissible_iff_lt_sInf F k hk).mp hadm
            rw [← hM_def, hM] at hlt
            have hkm : k < m := by exact_mod_cast hlt
            omega
        · exact le_sSup (Or.inl rfl)
      rw [hS, zero_add]
      symm
      exact max_eq_right (by exact_mod_cast hm)
    · push Not at hm
      have hm1 : 0 < m - 1 := by omega
      have hS : sSup S = ((m - 1 : ℕ) : ℕ∞) := by
        apply le_antisymm
        · apply sSup_le
          rintro r (rfl | ⟨k, hk, rfl, hadm⟩)
          · exact bot_le
          · have hlt := (admissible_iff_lt_sInf F k hk).mp hadm
            rw [← hM_def, hM] at hlt
            have hkm : k < m := by exact_mod_cast hlt
            exact_mod_cast (show k ≤ m - 1 by omega)
        · refine le_sSup (Or.inr ⟨m - 1, hm1, rfl, (admissible_iff_lt_sInf F (m - 1) hm1).mpr ?_⟩)
          rw [← hM_def, hM]; exact_mod_cast (show m - 1 < m by omega)
      rw [hS]
      have h1 : ((m - 1 : ℕ) : ℕ∞) + 1 = (m : ℕ∞) := by
        norm_cast
        omega
      rw [h1]
      symm
      exact max_eq_left (by exact_mod_cast (show 1 ≤ m by omega))
