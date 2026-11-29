import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R3

-- Problem: Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R3.H1
-- Credit: @mijuny

private lemma pow_mod3_of_mod3_eq_one {p e : ℕ} (hp : p % 3 = 1) : p ^ e % 3 = 1 := by
  rw [Nat.pow_mod, hp, one_pow]
  rfl

private lemma pow_mod3_of_mod3_eq_two_odd {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) :
    p ^ e % 3 = 2 := by
  obtain ⟨k, rfl⟩ := he
  have h4 : 2 ^ 2 % 3 = 1 := by norm_num
  rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h4, one_pow]
  norm_num

private lemma pow_mod3_of_mod3_eq_two_even {p e : ℕ} (hp : p % 3 = 2) (he : Even e) :
    p ^ e % 3 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have h4 : 2 ^ 2 % 3 = 1 := by norm_num
  rw [Nat.pow_mod, hp, ← two_mul, pow_mul, Nat.pow_mod, h4, one_pow]
  rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R3.H1 := by
  intro p e
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, he⟩
    have hm := pow_mod3_of_mod3_eq_two_odd hp he
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  · rintro (hp1 | ⟨hp2, he⟩)
    · have hm := pow_mod3_of_mod3_eq_one (e := e) hp1
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    · have hm := pow_mod3_of_mod3_eq_two_even hp2 he
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
