import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2.H1 := by
  intro a p r ha5 _ hpp hrp hp4 hr4 h2p hr_ord
  have hmul : 2 * p * ((r + 1) / (2 * p)) = r + 1 := Nat.mul_div_cancel' h2p
  refine ⟨?_, ?_, ?_⟩
  · have hdvd_a : 2 ^ (a.factorization 2) ∣ a :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    obtain ⟨m, ha_eq⟩ := hdvd_a
    have hm_not2 : ¬ 2 ∣ m := by
      rintro ⟨t, ht⟩
      have hpow : 2 ^ (a.factorization 2 + 1) ∣ a := ⟨t, by
        calc a = 2 ^ (a.factorization 2) * m := ha_eq
          _ = 2 ^ (a.factorization 2 + 1) * t := by rw [ht, pow_succ]; ring⟩
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow
      omega
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hdvd_pow : 2 ^ (2 ^ a.factorization 2) + 1 ∣ (2 ^ (2 ^ a.factorization 2)) ^ m + 1 ^ m :=
      Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ a.factorization 2)) 1 hm_odd
    rw [one_pow, ← pow_mul, ← ha_eq] at hdvd_pow
    exact hdvd_pow
  · by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨t, ht⟩ := hnot
    rw [ht] at hmul
    have hd4 : 4 ∣ r + 1 := ⟨p * t, by rw [← hmul]; ring⟩
    have hmod4 : (r + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd4
    omega
  · set k := min ((1 + p).factorization 2) (a.factorization 2)
    set q := (r + 1) / (2 * p)
    have hr1 : 1 ≤ r := hrp.one_le
    have hid : 2 * (p * (q + 1)) = (r - 1) + 2 * (1 + p) := by
      have hid2 : 2 * (p * (q + 1)) = 2 * p * q + 2 * p := by ring
      rw [hid2, hmul]
      omega
    have hd1 : 2 ^ (k + 1) ∣ r - 1 :=
      (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ a.factorization 2 + 1)).trans hr_ord
    have hd2_base : 2 ^ k ∣ 1 + p :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr (Nat.min_le_left _ _)
    have hd2 : 2 ^ (k + 1) ∣ 2 * (1 + p) := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 hd2_base
    have hd_sum : 2 * 2 ^ k ∣ 2 * (p * (q + 1)) := by
      rw [← pow_succ', hid]; exact dvd_add hd1 hd2
    have hd_pq : 2 ^ k ∣ p * (q + 1) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd_sum
    have hcop : Nat.Coprime (2 ^ k) p :=
      ((Nat.coprime_primes Nat.prime_two hpp).mpr (by omega)).pow_left k
    exact hcop.dvd_of_dvd_mul_left hd_pq
