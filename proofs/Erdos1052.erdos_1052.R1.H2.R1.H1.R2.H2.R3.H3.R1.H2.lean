import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1

-- Problem: Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1.H2
-- Credit: @mijuny; uses OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul

private lemma three_dvd_one_add_pow {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) :
    3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h4 : 2 ^ 2 % 3 = 1 := by norm_num
  have hm : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h4, one_pow]
    norm_num
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

private lemma card_mod3_le_fac3 (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H2 := by
  intro n hn S hS
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac_prod : ∀ q : ℕ, (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization q =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q := by
    intro q
    rw [Nat.factorization_prod (fun p _ => by omega)]
    simp [Finsupp.finset_sum_apply]
  have h2_rhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two, add_comm]
  have hsum2 : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
    have htotal := hfac_prod 2
    rw [hprod, h2_rhs] at htotal
    by_cases h2mem : 2 ∈ n.primeFactors
    · have h2pos : 1 ≤ n.factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2mem)
      have h2zero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
        have h1 : 2 ∣ (1 + 2 ^ n.factorization 2) - 2 ^ n.factorization 2 := Nat.dvd_sub hd h2p
        simp at h1
      rw [← Finset.add_sum_erase _ _ h2mem, h2zero, zero_add] at htotal
      exact htotal.symm
    · rw [Finset.erase_eq_of_notMem h2mem]
      exact htotal.symm
  have hpar1 : ∀ p ∈ n.primeFactors.erase 2, (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1 := by
    intro p hp hcase
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
    have hpow : p ^ n.factorization p % 4 = 1 := by
      rcases hcase with ⟨k, hk⟩ | hp4
      · have hp2_mod4 : p ^ 2 % 4 = 1 := by
          have h14 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases h14 with h1 | h3
          · rw [Nat.pow_mod, h1]
          · rw [Nat.pow_mod, h3]
        rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hp2_mod4, one_pow]
        rfl
      · rw [Nat.pow_mod, hp4, one_pow]
        rfl
    have hm0 : 1 + p ^ n.factorization p ≠ 0 := by omega
    have hdvd1 : 2 ^ 1 ∣ 1 + p ^ n.factorization p := by
      rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega
    have hndvd2 : ¬ 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega
    have hge1 : 1 ≤ (1 + p ^ n.factorization p).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp hdvd1
    have hlt2 : ¬ 2 ≤ (1 + p ^ n.factorization p).factorization 2 := fun h2 =>
      hndvd2 ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h2)
    omega
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpp, hp2, hp2n⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hpp, (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hp2n, hn0⟩⟩
  have hsimp : ∀ p ∈ (n.primeFactors.erase 2) \ S, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hp_er, hp_notS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2, hp_pf⟩ := Finset.mem_erase.mp hp_er
    have hpp := Nat.prime_of_mem_primeFactors hp_pf
    have hge1 : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_pf)
    have hlt2 : ¬ 2 ≤ n.factorization p := fun h2 =>
      hp_notS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have hmod3 : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
    have hle := card_mod3_le_fac3 n.primeFactors (fun p => n.factorization p)
    rw [hprod, Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add] at hle
    exact hle
  exact ⟨hsum2, hpar1, hSsub, hsimp, hmod3⟩
