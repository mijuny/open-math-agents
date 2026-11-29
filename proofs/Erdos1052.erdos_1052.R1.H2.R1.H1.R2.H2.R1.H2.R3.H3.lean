import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3.H3 := by
  intro n hpos hprod
  have hev : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hp1⟩ := Finset.mem_erase.mp hp
    have hpow : Odd (p ^ n.factorization p) :=
      Odd.pow ((Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2)
    obtain ⟨m, hm⟩ := hpow; omega
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors))
  have h2n0 : 2 * n ≠ 0 := by omega
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization h2n0).mp hdvd
  rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hle
  omega
