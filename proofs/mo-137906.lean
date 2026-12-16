import OMAStatements.S_mo_137906

open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_137906.main := by
  intro T w h₀ hs k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hset : ((OMA.S_mo_137906.tail k : Submodule ℂ OMA.S_mo_137906.H) : Set OMA.S_mo_137906.H) =
        ⋂ i : Fin k, ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).ker : Set OMA.S_mo_137906.H) := by
      ext x
      simp [OMA.S_mo_137906.tail]
    rw [hset]
    exact isClosed_iInter fun i =>
      isClosed_eq (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).continuous continuous_const
  · intro hbot
    let e : OMA.S_mo_137906.H := lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)
    have he_mem : e ∈ OMA.S_mo_137906.tail k := by
      simp only [OMA.S_mo_137906.tail, Submodule.mem_iInf, LinearMap.mem_ker]
      intro i
      change lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) i.val = 0
      rw [lp.single_apply]
      simp [Nat.ne_of_lt i.isLt]
    rw [hbot, Submodule.mem_bot] at he_mem
    have hval := congr_arg (fun f : OMA.S_mo_137906.H => f k) he_mem
    simp [e, lp.single_apply] at hval
  · intro htop
    let e : OMA.S_mo_137906.H := lp.single (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ)
    have he_mem : e ∈ OMA.S_mo_137906.tail k := by
      rw [htop]
      trivial
    simp only [OMA.S_mo_137906.tail, Submodule.mem_iInf, LinearMap.mem_ker] at he_mem
    have h0 := he_mem ⟨0, hk⟩
    change lp.single (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ) 0 = 0 at h0
    simp [lp.single_apply] at h0
  · intro x hx
    simp only [OMA.S_mo_137906.tail, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    intro i
    change T x i.val = 0
    cases hi : i.val with
    | zero => exact h₀ x
    | succ n =>
      rw [hs x n]
      have hn : n < k := by omega
      have hxn : x n = 0 := hx ⟨n, hn⟩
      rw [hxn, mul_zero]
