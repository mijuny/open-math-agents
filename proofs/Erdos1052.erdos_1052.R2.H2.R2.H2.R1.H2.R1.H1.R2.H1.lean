import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R2

-- Problem: Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R2.H1
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro p e hp hp2 hcase
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hpow : p ^ e % 4 = 1 := by
    rcases hcase with ⟨k, rfl⟩ | hp4
    · have hp2_mod4 : p ^ 2 % 4 = 1 := by
        have h14 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h14 with h1 | h3
        · rw [Nat.pow_mod, h1]
        · rw [Nat.pow_mod, h3]
      rw [← two_mul, pow_mul, Nat.pow_mod, hp2_mod4, one_pow]
      rfl
    · rw [Nat.pow_mod, hp4, one_pow]
      rfl
  have hm0 : 1 + p ^ e ≠ 0 := by omega
  have hdvd1 : 2 ^ 1 ∣ 1 + p ^ e := by
    rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega
  have hndvd2 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp hdvd1
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h2 =>
    hndvd2 ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h2)
  omega
