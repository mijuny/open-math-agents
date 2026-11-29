import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2.H3 := by
  intro a ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hodd : Odd (2 ^ (k + 1) + 1) := ⟨2 ^ k, by rw [pow_succ]; ring⟩
  have hnd : ¬ 2 ∣ 1 + 2 ^ (k + 1) := by
    intro hd; obtain ⟨m, hm⟩ := hodd; omega
  exact ⟨Nat.factorization_eq_zero_of_not_dvd hnd, hodd⟩
