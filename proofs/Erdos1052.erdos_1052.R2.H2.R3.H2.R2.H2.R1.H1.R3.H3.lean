import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H3 := by
  intro n h1 hprod
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at h1
  have hd2 : 2 ^ 1 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr h1
  have hmem2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by simpa only [pow_one] using hd2, hn0⟩
  have hdvd_2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [add_comm, ← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem2
  have hdvd_pow : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    calc 2 * n = 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) := by
          rw [Nat.mul_div_cancel' hdvd_pow]
      _ = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
          rw [pow_succ']
          ring
  rw [h2n_eq] at hdvd_2n
  obtain ⟨m, hm⟩ : ∃ m, n.factorization 2 = m + 1 := ⟨n.factorization 2 - 1, by omega⟩
  have hnd2 : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [hm, pow_succ']
    rintro ⟨k, hk⟩
    omega
  have hcop : (2 ^ n.factorization 2 + 1).Coprime (2 ^ (n.factorization 2 + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd_2n
