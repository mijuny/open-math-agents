import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R3

-- Problem: Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R3.H3
-- Credit: @mijuny; uses divisor-sum lemmas from OMA.R_Erdos1052_erdos_1052_R2 (@ubuwaits, @adammcarter)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R3.H3 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
    exact hsum
  have hge1 : 1 ≤ n.factorization 2 := by
    by_contra hlt
    have hf2 : n.factorization 2 = 0 := by omega
    have h2ndvd : ¬ 2 ∣ n := by
      intro hd
      have hpos2 : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn0 hd
      omega
    have hcard_le1 : n.primeFactors.card ≤ 1 := by
      by_contra hge2
      have h2card : 2 ≤ n.primeFactors.card := by omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
      have hpe : 2 ∣ 1 + p ^ n.factorization p := by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := fun h => h2ndvd (h ▸ Nat.dvd_of_mem_primeFactors hp)
        have hodd := hpp.odd_of_ne_two hp2
        have hpow : Odd (p ^ n.factorization p) := hodd.pow
        obtain ⟨k, hk⟩ := hpow
        exact ⟨k + 1, by omega⟩
      have hqe : 2 ∣ 1 + q ^ n.factorization q := by
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := fun h => h2ndvd (h ▸ Nat.dvd_of_mem_primeFactors hq)
        have hodd := hqp.odd_of_ne_two hq2
        have hpow : Odd (q ^ n.factorization q) := hodd.pow
        obtain ⟨k, hk⟩ := hpow
        exact ⟨k + 1, by omega⟩
      have hq_er : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
      have hsplit : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) =
          (1 + p ^ n.factorization p) * ((1 + q ^ n.factorization q) *
            ∏ r ∈ (n.primeFactors.erase p).erase q, (1 + r ^ n.factorization r)) := by
        rw [← Finset.mul_prod_erase n.primeFactors (fun r => 1 + r ^ n.factorization r) hp,
          ← Finset.mul_prod_erase (n.primeFactors.erase p) (fun r => 1 + r ^ n.factorization r) hq_er]
      have h4 : 4 ∣ 2 * n := by
        rw [← hprod, hsplit, ← mul_assoc]
        exact dvd_mul_of_dvd_left (mul_dvd_mul hpe hqe) _
      obtain ⟨k, hk⟩ := h4
      exact h2ndvd ⟨k, by omega⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with hc0 | hc1
    · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
      rw [hemp, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
      have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
        OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
      rw [hp_eq, Finset.prod_singleton] at hprod hself
      have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpe_pos : 1 ≤ n.factorization p :=
        hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
      have h1lt : 1 < p ^ n.factorization p :=
        one_lt_pow₀ hpp.one_lt (by omega)
      omega
  refine ⟨hge1, ?_⟩
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdvd_lhs : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hprod, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2pow_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    have hmul : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
      Nat.mul_div_cancel' h2pow_dvd
    rw [pow_succ', mul_assoc, hmul]
  rw [h2n_eq] at hdvd_lhs
  have hcop2 : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ (2 ^ n.factorization 2 + 1) - 2 ^ n.factorization 2 := Nat.dvd_sub hd h2p
    simp at h1
  exact (hcop2.pow_right (n.factorization 2 + 1)).dvd_of_dvd_mul_left hdvd_lhs
