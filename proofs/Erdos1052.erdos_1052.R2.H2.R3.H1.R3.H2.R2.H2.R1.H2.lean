import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1

-- Problem: Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H2.R1.H2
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H2 := by
  intro q a hq hq3 hord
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
  have hk_prime : k.Prime := by
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun x hx2 hxk hdvd_k => ?_⟩
    obtain ⟨y, hxy⟩ := hdvd_k
    have hdvd : 2 ^ x - 1 ∣ q := by
      have h := two_pow_sub_one_dvd_mul x y
      rw [← hxy, h1q] at h
      simpa using h
    have hgt1 : 1 < 2 ^ x - 1 := by
      have : 4 ≤ 2 ^ x := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hx2)
      omega
    have hltq : 2 ^ x - 1 < q := by
      have : 2 ^ x < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hxk
      omega
    rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega
  have hk_odd : Odd k := hk_prime.odd_of_ne_two (by omega)
  have h8 : 8 ∣ 2 ^ k := by
    have : 2 ^ 3 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk3
    simpa using this
  have hq7 : 7 ≤ q := by
    have : 8 ≤ 2 ^ k := Nat.le_of_dvd (by positivity) h8
    omega
  have h2k_mod3 : 2 ^ k % 3 = 2 := by
    obtain ⟨m, hm⟩ := hk_odd
    have h4 : 2 ^ 2 % 3 = 1 := by norm_num
    rw [hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h4, one_pow]
    norm_num
  have hq24 : q % 24 = 7 := by
    obtain ⟨t, ht⟩ := h8
    omega
  refine ⟨hq7, hq24, ?_⟩
  intro hdvd
  haveI : Fact (1 < q) := ⟨by omega⟩
  have h2k_eq1 : (2 : ZMod q) ^ k = 1 := by
    have hcast : ((2 ^ k : ℕ) : ZMod q) = ((1 + q : ℕ) : ZMod q) := congrArg Nat.cast h1q
    push_cast at hcast
    simpa using hcast
  have h2a_neg1 : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2_ne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h10 : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero h10
  have hord_dvd_k : orderOf (2 : ZMod q) ∣ k := orderOf_dvd_of_pow_eq_one h2k_eq1
  have hord_ne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h
    rw [orderOf_eq_one_iff] at h
    exact h2_ne1 h
  have hord_eq_k : orderOf (2 : ZMod q) = k :=
    (hk_prime.eq_one_or_self_of_dvd _ hord_dvd_k).resolve_left hord_ne1
  have h2_2a : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, h2a_neg1]
    norm_num
  have hk_dvd_2a : k ∣ 2 * a := by
    rw [← hord_eq_k]
    exact orderOf_dvd_of_pow_eq_one h2_2a
  have hcop : Nat.Coprime k 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hk_prime).mp hd
    omega
  have hk_dvd_a : k ∣ a := hcop.dvd_of_dvd_mul_left hk_dvd_2a
  obtain ⟨t, rfl⟩ := hk_dvd_a
  have h2a_eq1 : (2 : ZMod q) ^ (k * t) = 1 := by
    rw [pow_mul, h2k_eq1, one_pow]
  rw [h2a_eq1] at h2a_neg1
  have h2z : ((2 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination h2a_neg1
  have hq_dvd_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
  have := Nat.le_of_dvd (by norm_num) hq_dvd_2
  omega
