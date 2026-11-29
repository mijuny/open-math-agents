import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H1_R2
import Mathlib

private theorem pow_mod4 (p : ℕ) : ∀ e : ℕ,
    (p % 4 = 1 → p ^ e % 4 = 1) ∧
    (p % 4 = 3 → (Even e → p ^ e % 4 = 1) ∧ (Odd e → p ^ e % 4 = 3))
  | 0 => ⟨fun _ => by simp, fun _ => ⟨fun _ => by simp, fun ⟨k, hk⟩ => by omega⟩⟩
  | e + 1 => by
    obtain ⟨ih1, ih2⟩ := pow_mod4 p e
    refine ⟨fun hp1 => ?_, fun hp3 => ⟨fun hev => ?_, fun hodd => ?_⟩⟩
    · rw [pow_succ, Nat.mul_mod, ih1 hp1, hp1]
    · obtain ⟨k, hk⟩ := hev
      have ho : Odd e := ⟨k - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod, (ih2 hp3).2 ho, hp3]
    · obtain ⟨k, hk⟩ := hodd
      have he : Even e := ⟨k, by omega⟩
      rw [pow_succ, Nat.mul_mod, (ih2 hp3).1 he, hp3]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H1_R2.H1 := by
  intro p e hp hp2 hcond
  obtain ⟨h1, h3⟩ := pow_mod4 p e
  have hm1 : p ^ e % 4 = 1 := by
    rcases hcond with hev | hp1
    · obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
      have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hcases with c1 | c3
      · exact h1 c1
      · exact (h3 c3).1 hev
    · exact h1 hp1
  have h0 : 1 + p ^ e ≠ 0 := by positivity
  have hd2 : 2 ∣ 1 + p ^ e := by omega
  have hnd4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization h0).mp hd2
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h2 =>
    hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization h0).mpr h2)
  omega
