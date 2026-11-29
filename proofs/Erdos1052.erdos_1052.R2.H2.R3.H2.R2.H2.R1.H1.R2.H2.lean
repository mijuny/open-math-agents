import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2.H2 := by
  rintro p e hp hp2 hp4 ⟨m, rfl⟩
  obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := m)
  have hpm2_mod : p ^ (2 * m) % 4 = 1 := by
    have hpm2 : p ^ (2 * m) = 4 * (k * k + k) + 1 := by
      rw [two_mul, pow_add, hk]
      ring
    omega
  have hpe4 : p ^ (2 * m + 1) % 4 = 3 := by
    rw [pow_succ, Nat.mul_mod, hpm2_mod, hp4]
  have hd4 : 2 ^ 2 ∣ 1 + p ^ (2 * m + 1) := ⟨(1 + p ^ (2 * m + 1)) / 4, by omega⟩
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd4
