import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R3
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R3.H1 := by
  intro p e
  obtain ⟨h1, h2⟩ := pow_mod3 p e
  refine ⟨fun ⟨hp2, ho⟩ => ?_, fun h => ?_⟩
  · have hm := (h2 hp2).2 ho; omega
  · rcases h with hp1 | ⟨hp2, hev⟩
    · have hm := h1 hp1; omega
    · have hm := (h2 hp2).1 hev; omega
