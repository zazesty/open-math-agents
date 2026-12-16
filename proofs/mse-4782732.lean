import OMAStatements.S_mse_4782732
import Mathlib

private def findP (m : ℕ) : ℕ :=
  match List.find? (fun p => Nat.Prime p && Nat.Prime (m - p)) (List.range m) with
  | some p => p
  | none => 2

private lemma check_all : ∀ k : Fin 47,
    let n := 7 + 2 * k.1
    let p := findP (n - 3)
    let q := n - 3 - p
    p.Prime ∧ q.Prime ∧ n = 3 + p + q := by
  decide

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  intro n hlo hhi hn
  have hk : (n - 7) / 2 < 47 := by omega
  have h := check_all ⟨(n - 7) / 2, hk⟩
  have heq : 7 + 2 * ((n - 7) / 2) = n := by omega
  rw [heq] at h
  exact ⟨findP (n - 3), n - 3 - findP (n - 3), h⟩
