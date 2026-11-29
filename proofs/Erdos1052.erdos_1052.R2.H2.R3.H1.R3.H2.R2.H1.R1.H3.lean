import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1

-- Problem: Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R1.H3
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H3 := by
  intro r M hr hr3 hM
  have hr_odd := hr.odd_of_ne_two (by omega)
  have h2_dvd : 2 ∣ 1 + r := by obtain ⟨k, hk⟩ := hr_odd; exact ⟨k + 1, by omega⟩
  have h1r_ne0 : 1 + r ≠ 0 := by omega
  have hord_pos : 0 < ordCompl[2] (1 + r) :=
    Nat.pos_of_ne_zero (Nat.ordCompl_pos 2 h1r_ne0).ne'
  have hq_dvd_ord : ∀ q ∈ M, q ∣ ordCompl[2] (1 + r) := by
    intro q hq
    obtain ⟨hqp, hq7, hqd⟩ := hM q hq
    have hcop : Nat.Coprime q (2 ^ (1 + r).factorization 2) := by
      have hcop2 : Nat.Coprime q 2 := by
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        intro hd
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp hd
        omega
      exact hcop2.pow_right _
    have hmul : 2 ^ (1 + r).factorization 2 * ordCompl[2] (1 + r) = 1 + r :=
      Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2
    rw [← hmul] at hqd
    exact hcop.dvd_of_dvd_mul_left hqd
  have hprod_dvd : (∏ q ∈ M, q) ∣ ordCompl[2] (1 + r) :=
    Finset.prod_primes_dvd _ (fun q hq => (hM q hq).1.prime) hq_dvd_ord
  have hprod_le_ord : ∏ q ∈ M, q ≤ ordCompl[2] (1 + r) := Nat.le_of_dvd hord_pos hprod_dvd
  have h7pow : 7 ^ M.card ≤ ∏ q ∈ M, q := by
    calc 7 ^ M.card = ∏ _q ∈ M, 7 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ M, q := Finset.prod_le_prod (fun _ _ => by norm_num) (fun q hq => (hM q hq).2.1)
  have hfac2_ge1 : 1 ≤ (1 + r).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd h1r_ne0 h2_dvd
  have h2ord_le : 2 * ordCompl[2] (1 + r) ≤ 1 + r := by
    have h2le : 2 ≤ 2 ^ (1 + r).factorization 2 := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hfac2_ge1
    calc 2 * ordCompl[2] (1 + r)
        ≤ 2 ^ (1 + r).factorization 2 * ordCompl[2] (1 + r) := Nat.mul_le_mul_right _ h2le
      _ = 1 + r := Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2
  refine ⟨h7pow.trans hprod_le_ord, by omega, ?_⟩
  intro q hq
  have hq_le_ord : q ≤ ordCompl[2] (1 + r) := Nat.le_of_dvd hord_pos (hq_dvd_ord q hq)
  have hq7 : 7 ≤ q := (hM q hq).2.1
  exact ⟨by omega, by omega⟩
