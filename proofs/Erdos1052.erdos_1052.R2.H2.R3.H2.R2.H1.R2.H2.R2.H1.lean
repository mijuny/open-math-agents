import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2
import Mathlib

private lemma pow_mod_four_eq_one_of_mod_four_eq_one {p : ℕ} (hp4 : p % 4 = 1) :
    ∀ e : ℕ, p ^ e % 4 = 1
  | 0 => by simp
  | e + 1 => by
    rw [pow_succ, Nat.mul_mod, pow_mod_four_eq_one_of_mod_four_eq_one hp4 e, hp4]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2.H1 := by
  intro p e hp hp2 hcond
  have hpe4 : p ^ e % 4 = 1 := by
    rcases hcond with ⟨m, rfl⟩ | hp4
    · obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := m)
      have hsq : p ^ (m + m) = 4 * (k * k + k) + 1 := by
        rw [pow_add, hk]
        ring
      omega
    · exact pow_mod_four_eq_one_of_mod_four_eq_one hp4 e
  have hd2 : 2 ^ 1 ∣ 1 + p ^ e := ⟨(1 + p ^ e) / 2, by omega⟩
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd2
  have hnd4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by
    rintro ⟨q, hq⟩
    omega
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 :=
    fun hge2 => hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hge2)
  omega
