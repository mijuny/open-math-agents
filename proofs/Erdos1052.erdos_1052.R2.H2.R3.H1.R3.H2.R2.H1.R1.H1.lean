import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1

-- Problem: Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R1.H1
-- Credit: @mijuny

private lemma two_pow_sub_one_dvd_mul (a : ℕ) : ∀ b : ℕ, 2 ^ a - 1 ∣ 2 ^ (a * b) - 1
  | 0 => by simp
  | b + 1 => by
    have ih := two_pow_sub_one_dvd_mul a b
    have h1 : 1 ≤ 2 ^ (a * b) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have heq : 2 ^ (a * (b + 1)) - 1 = (2 ^ (a * b) - 1) * 2 ^ a + (2 ^ a - 1) := by
      have hmul : 2 ^ (a * (b + 1)) = 2 ^ (a * b) * 2 ^ a := by rw [mul_add, mul_one, pow_add]
      have hdist : (2 ^ (a * b) - 1) * 2 ^ a + 2 ^ a = 2 ^ (a * b) * 2 ^ a := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
      omega
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H1 := by
  intro q hq hq3 hord
  set k := (1 + q).factorization 2
  have h1q : 2 ^ k = 1 + q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hord, mul_one] at h
    exact h
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k ≤ 2 := by omega
    have hpow : 2 ^ k ≤ 4 := (Nat.pow_le_pow_right (by norm_num) hk2).trans (by norm_num)
    omega
  refine ⟨hk3, ?_⟩
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun a ha2 hak hdvd_k => ?_⟩
  obtain ⟨b, hab⟩ := hdvd_k
  have hdvd : 2 ^ a - 1 ∣ q := by
    have h := two_pow_sub_one_dvd_mul a b
    rw [← hab, h1q] at h
    simpa using h
  have hgt1 : 1 < 2 ^ a - 1 := by
    have : 4 ≤ 2 ^ a := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) ha2)
    omega
  have hltq : 2 ^ a - 1 < q := by
    have : 2 ^ a < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hak
    omega
  rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega
