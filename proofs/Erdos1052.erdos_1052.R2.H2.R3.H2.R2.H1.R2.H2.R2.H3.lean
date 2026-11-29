import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2.H3 := by
  intro a ha
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  have hnd2 : ¬ 2 ^ 1 ∣ 1 + 2 ^ (m + 1) := by
    rw [pow_one, pow_succ']
    rintro ⟨k, hk⟩
    omega
  have hfac0 : (1 + 2 ^ (m + 1)).factorization 2 = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (1 + 2 ^ (m + 1)).factorization 2 := by omega
    exact hnd2 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hge1)
  exact ⟨hfac0, ⟨2 ^ m, by rw [pow_succ']⟩⟩
