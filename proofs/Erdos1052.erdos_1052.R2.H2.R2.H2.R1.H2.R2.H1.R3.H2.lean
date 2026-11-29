import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R3

-- Problem: Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H1.R3.H2
-- Credit: @mijuny

private lemma three_dvd_one_add_pow {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) :
    3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h4 : 2 ^ 2 % 3 = 1 := by norm_num
  have hm : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h4, one_pow]
    norm_num
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R3.H2 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_ne : 1 + a ^ e a ≠ 0 := by omega
    have hs_ne : ∏ p ∈ s, (1 + p ^ e p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => by omega
    rw [Finset.prod_insert ha, Nat.factorization_mul ha_ne hs_ne, Finsupp.add_apply]
    rw [Finset.filter_insert]
    split_ifs with h
    · have ha_not : a ∉ s.filter (fun p => p % 3 = 2 ∧ Odd (e p)) := fun hm =>
        ha (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem ha_not]
      have hdvd : 3 ^ 1 ∣ 1 + a ^ e a := by
        rw [pow_one]
        exact three_dvd_one_add_pow h.1 h.2
      have hge1 : 1 ≤ (1 + a ^ e a).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization ha_ne).mp hdvd
      omega
    · omega
