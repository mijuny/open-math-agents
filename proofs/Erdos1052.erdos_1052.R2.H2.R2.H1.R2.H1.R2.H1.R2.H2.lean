import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H1_R2

-- Problem: Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R2.H1.R2.H2
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H1_R2.H2 := by
  intro p e _ _ hp4 he
  obtain ⟨k, rfl⟩ := he
  have hpow : p ^ (2 * k + 1) % 4 = 3 := by
    have h9 : 3 ^ 2 % 4 = 1 := by norm_num
    rw [Nat.pow_mod, hp4, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h9, one_pow]
    norm_num
  have hm0 : 1 + p ^ (2 * k + 1) ≠ 0 := by omega
  have hdvd4 : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]
    omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp hdvd4
