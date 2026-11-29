import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2

-- Problem: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R3.H2.R2.H1
-- Credit: @mijuny; uses unitary divisor-sum lemmas from OMA.R_Erdos1052_erdos_1052_R1 (@ubuwaits, @adammcarter)

open Finset OMA.R_Erdos1052_erdos_1052_R1

private lemma two_pow_add_one_mod3 {a : ℕ} (hodd : a % 2 = 1) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    have h4 : (2 ^ 2) % 3 = 1 := by norm_num
    rw [h4, one_pow]
    norm_num
  omega

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2.H1 := by
  intro n hn hu h3 hodd h5 h11 h19 h2331 ha7 hq
  have hn0 : n ≠ 0 := hn.2.ne'
  set a := padicValNat 2 n
  have ha_eq : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  set q := (2 ^ a + 1) / 3
  have h3dvd : 3 ∣ 2 ^ a + 1 := two_pow_add_one_mod3 hodd
  have h3q : 3 * q = 2 ^ a + 1 := Nat.mul_div_cancel' h3dvd
  have h2a_ge : 128 ≤ 2 ^ a := (by norm_num : 128 ≤ 2 ^ 7).trans (Nat.pow_le_pow_right (by norm_num) ha7)
  have hq43 : 43 ≤ q := by omega
  have hq_ne2 : q ≠ 2 := by omega
  have hq_ne3 : q ≠ 3 := by omega
  have h2_mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    have : 2 ^ 1 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr (by omega)
    simpa using this
  have hprod_n : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have h1_2a_dvd : 1 + 2 ^ a ∣ 2 * n := by
    rw [← hprod_n, ← ha_eq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2_mem
  have hq_dvd_2n : q ∣ 2 * n := (show q ∣ 1 + 2 ^ a by exact ⟨3, by omega⟩).trans h1_2a_dvd
  have hq_cop2 : q.Coprime 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro hd
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd).symm
  have hq_dvd_n : q ∣ n := hq_cop2.dvd_of_dvd_mul_left hq_dvd_2n
  have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_n, hn0⟩
  have hq_not_sq : ¬ q ^ 2 ∣ n := fun hsq => hq_ne3 ((hu q).mp ⟨hq, hq_ne2, hsq⟩)
  have hfq : n.factorization q = 1 := by
    have h1 : 1 ≤ n.factorization q :=
      (hq.pow_dvd_iff_le_factorization (k := 1) hn0).mp (by simpa using hq_dvd_n)
    have h2 : ¬ 2 ≤ n.factorization q := fun h =>
      hq_not_sq ((hq.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  have h4_dvd_n : 4 ∣ n := by
    have : 2 ^ 2 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr (by omega)
    simpa using this
  have h4q_dvd_n : 4 * q ∣ n := by
    have hcop4q : (4 : ℕ).Coprime q := by
      have : (2 ^ 2 : ℕ).Coprime q := (hq_cop2.symm).pow_left 2
      simpa using this
    exact hcop4q.mul_dvd_of_dvd_of_dvd h4_dvd_n hq_dvd_n
  set m := n / (4 * q)
  have h4qm : 4 * q * m = n := Nat.mul_div_cancel' h4q_dvd_n
  have hm0 : m ≠ 0 := by
    intro hm
    rw [hm, mul_zero] at h4qm
    exact hn0 h4qm.symm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hfac_4q : (4 * q).factorization = Finsupp.single 2 2 + Finsupp.single q 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_mul (by positivity) hq.ne_zero,
      Nat.Prime.factorization_pow Nat.prime_two, hq.factorization]
  have hfac_n_eq : n.factorization = (4 * q).factorization + m.factorization := by
    rw [← h4qm, Nat.factorization_mul (by positivity) hm0]
  have hfm2 : m.factorization 2 + 2 = a := by
    have h := congrArg (fun f : ℕ →₀ ℕ => f 2) hfac_n_eq
    simp only [hfac_4q, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hq_ne2.symm, add_zero] at h
    linarith [ha_eq]
  have hfmq : m.factorization q = 0 := by
    have h := congrArg (fun f : ℕ →₀ ℕ => f q) hfac_n_eq
    simp only [hfac_4q, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hq_ne2, zero_add] at h
    linarith [hfq]
  have hfm_other : ∀ p, p ≠ 2 → p ≠ q → m.factorization p = n.factorization p := by
    intro p hp2 hpq
    have h := congrArg (fun f : ℕ →₀ ℕ => f p) hfac_n_eq
    simp only [hfac_4q, Finsupp.add_apply, Finsupp.single_apply,
      if_neg hp2.symm, if_neg hpq.symm, zero_add] at h
    exact h.symm
  have hpf_m : m.primeFactors = n.primeFactors.erase q := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
    by_cases hpq : p = q
    · subst hpq
      simp only [not_true_eq_false, false_and, iff_false, not_and]
      intro hpp hdvd _
      have h1 : 1 ≤ m.factorization q :=
        (hpp.pow_dvd_iff_le_factorization (k := 1) hm0).mp (by simpa using hdvd)
      linarith [hfmq]
    · by_cases hp2 : p = 2
      · subst hp2
        simp only [hpq, not_false_eq_true, true_and, Nat.prime_two, true_and, hm0, hn0, and_true]
        constructor
        · intro _; exact (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn0).mpr (by omega) |> fun h => by simpa using h
        · intro _; exact (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hm0).mpr (by omega) |> fun h => by simpa using h
      · simp only [hpq, not_false_eq_true, true_and]
        constructor
        · rintro ⟨hpp, hdvd, _⟩
          refine ⟨hpp, ?_, hn0⟩
          have h1 : 1 ≤ m.factorization p :=
            (hpp.pow_dvd_iff_le_factorization (k := 1) hm0).mp (by simpa using hdvd)
          rw [hfm_other p hp2 hpq] at h1
          simpa using (hpp.pow_dvd_iff_le_factorization (k := 1) hn0).mpr h1
        · rintro ⟨hpp, hdvd, _⟩
          refine ⟨hpp, ?_, hm0⟩
          have h1 : 1 ≤ n.factorization p :=
            (hpp.pow_dvd_iff_le_factorization (k := 1) hn0).mp (by simpa using hdvd)
          rw [← hfm_other p hp2 hpq] at h1
          simpa using (hpp.pow_dvd_iff_le_factorization (k := 1) hm0).mpr h1
  have h2_mem_m : 2 ∈ m.primeFactors := by
    rw [hpf_m]
    exact Finset.mem_erase.mpr ⟨hq_ne2.symm, h2_mem⟩
  have hprod_eq_rest :
      ∏ p ∈ m.primeFactors.erase 2, (1 + p ^ m.factorization p) =
      ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p) := by
    rw [hpf_m]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpq : p ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    rw [hfm_other p hp2 hpq]
  have hkey_mul : (1 + q) * (1 + 2 ^ a) = 4 * q * (1 + 2 ^ (a - 2)) := by
    have h2a_split : 2 ^ a = 4 * 2 ^ (a - 2) := by
      have : a = 2 + (a - 2) := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    nlinarith
  have hprod_n_split :
      (1 + q) * (1 + 2 ^ a) * ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p) =
      2 * n := by
    have h1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (1 + q ^ n.factorization q) * ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) :=
      (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hq_mem).symm
    have h2_mem_er : 2 ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨hq_ne2.symm, h2_mem⟩
    have h2 : ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) =
        (1 + 2 ^ n.factorization 2) *
          ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p) :=
      (Finset.mul_prod_erase (n.primeFactors.erase q) (fun p => 1 + p ^ n.factorization p) h2_mem_er).symm
    rw [h1, h2, hfq, pow_one, ha_eq, ← mul_assoc] at hprod_n
    exact hprod_n
  have hprod_m : ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) = 2 * m := by
    have hm_split : ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) =
        (1 + 2 ^ (a - 2)) * ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p) := by
      rw [← Finset.mul_prod_erase m.primeFactors (fun p => 1 + p ^ m.factorization p) h2_mem_m,
        show m.factorization 2 = a - 2 by omega, hprod_eq_rest]
    have h4q_pos : 0 < 4 * q := by positivity
    apply Nat.eq_of_mul_eq_mul_left h4q_pos
    calc 4 * q * ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
        = 4 * q * ((1 + 2 ^ (a - 2)) *
            ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p)) := by rw [hm_split]
      _ = (4 * q * (1 + 2 ^ (a - 2))) *
            ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p) := by ring
      _ = (1 + q) * (1 + 2 ^ a) *
            ∏ p ∈ (n.primeFactors.erase q).erase 2, (1 + p ^ n.factorization p) := by rw [← hkey_mul]
      _ = 2 * n := hprod_n_split
      _ = 4 * q * (2 * m) := by rw [← h4qm]; ring
  have hm_up : Erdos1052.IsUnitaryPerfect m := by
    refine ⟨?_, hm_pos⟩
    have h1 := sum_udiv_eq_sum_proper_add hm0
    have h2 := sum_udiv_eq_prod hm0
    rw [hprod_m] at h2
    omega
  have hdvd_other : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q → (p ∣ m ↔ p ∣ n) := by
    intro p hpp hp2 hpq
    have hm1 : p ∣ m ↔ 1 ≤ m.factorization p := by
      simpa [pow_one] using hpp.pow_dvd_iff_le_factorization (k := 1) hm0
    have hn1 : p ∣ n ↔ 1 ≤ n.factorization p := by
      simpa [pow_one] using hpp.pow_dvd_iff_le_factorization (k := 1) hn0
    rw [hm1, hn1, hfm_other p hp2 hpq]
  refine ⟨m, hm_up, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨hpp, hp2, hp2m⟩
      have hpm : 2 ≤ m.factorization p := (hpp.pow_dvd_iff_le_factorization hm0).mp hp2m
      have hpq : p ≠ q := by rintro rfl; omega
      rw [hfm_other p hp2 hpq] at hpm
      exact (hu p).mp ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr hpm⟩
    · rintro rfl
      refine ⟨Nat.prime_three, by decide, ?_⟩
      apply (Nat.prime_three.pow_dvd_iff_le_factorization hm0).mpr
      rw [hfm_other 3 (by decide) hq_ne3.symm, h3]
      omega
  · rw [hfm_other 3 (by decide) hq_ne3.symm, h3]
  · rw [← Nat.factorization_def m Nat.prime_two]; exact hfm2
  · exact (hdvd_other 5 (by norm_num) (by omega) (by omega)).mpr h5
  · exact (hdvd_other 11 (by norm_num) (by omega) (by omega)).mpr h11
  · exact (hdvd_other 19 (by norm_num) (by omega) (by omega)).mpr h19
  · rcases h2331 with h23 | h31
    · exact Or.inl ((hdvd_other 23 (by norm_num) (by omega) (by omega)).mpr h23)
    · exact Or.inr ((hdvd_other 31 (by norm_num) (by omega) (by omega)).mpr h31)
