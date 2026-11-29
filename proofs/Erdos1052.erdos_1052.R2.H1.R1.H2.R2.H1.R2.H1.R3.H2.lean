import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R3
import Mathlib

private theorem pow_mod3 (p : ℕ) : ∀ e : ℕ,
    (p % 3 = 1 → p ^ e % 3 = 1) ∧
    (p % 3 = 2 → (Even e → p ^ e % 3 = 1) ∧ (Odd e → p ^ e % 3 = 2))
  | 0 => ⟨fun _ => by simp, fun _ => ⟨fun _ => by simp, fun ⟨k, hk⟩ => by omega⟩⟩
  | e + 1 => by
    obtain ⟨ih1, ih2⟩ := pow_mod3 p e
    refine ⟨fun hp1 => ?_, fun hp2 => ⟨fun hev => ?_, fun hodd => ?_⟩⟩
    · rw [pow_succ, Nat.mul_mod, ih1 hp1, hp1]
    · obtain ⟨k, hk⟩ := hev
      have ho : Odd e := ⟨k - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod, (ih2 hp2).2 ho, hp2]
    · obtain ⟨k, hk⟩ := hodd
      have he : Even e := ⟨k, by omega⟩
      rw [pow_succ, Nat.mul_mod, (ih2 hp2).1 he, hp2]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R3.H2 := by
  classical
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : 1 + a ^ e a ≠ 0 := by positivity
    have h2 : (∏ p ∈ s, (1 + p ^ e p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    rw [Finset.filter_insert, Finset.prod_insert ha,
        Nat.factorization_mul h1 h2, Finsupp.coe_add, Pi.add_apply]
    split_ifs with h
    · have ha_not : a ∉ s.filter (fun p => p % 3 = 2 ∧ Odd (e p)) :=
        fun hm => ha (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem ha_not]
      have hm := ((pow_mod3 a (e a)).2 h.1).2 h.2
      have hd3 : 3 ∣ 1 + a ^ e a := by omega
      have hge1 : 1 ≤ (1 + a ^ e a).factorization 3 :=
        (Nat.prime_three.dvd_iff_one_le_factorization h1).mp hd3
      omega
    · omega
