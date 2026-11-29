import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3
import Mathlib

private lemma pow_even_mod_three {p : ℕ} (hp3 : p % 3 = 2) : ∀ m : ℕ, p ^ (2 * m) % 3 = 1
  | 0 => by simp
  | m + 1 => by
    have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hstep, pow_succ, pow_succ, Nat.mul_mod, Nat.mul_mod (p ^ (2 * m)), pow_even_mod_three hp3 m, hp3]

private lemma pow_mod_three_eq_one {p : ℕ} (hp3 : p % 3 = 1) : ∀ e : ℕ, p ^ e % 3 = 1
  | 0 => by simp
  | e + 1 => by
    rw [pow_succ, Nat.mul_mod, pow_mod_three_eq_one hp3 e, hp3]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H1 := by
  intro p e
  refine ⟨?_, ?_⟩
  · rintro ⟨hp3, m, rfl⟩
    have hm := pow_even_mod_three hp3 m
    have hmod : p ^ (2 * m + 1) % 3 = 2 := by
      rw [pow_succ, Nat.mul_mod, hm, hp3]
    exact ⟨(1 + p ^ (2 * m + 1)) / 3, by omega⟩
  · rintro (hp1 | ⟨hp2, m, rfl⟩)
    · have hm := pow_mod_three_eq_one hp1 e
      rintro ⟨k, hk⟩
      omega
    · rw [← two_mul]
      have hm := pow_even_mod_three hp2 m
      rintro ⟨k, hk⟩
      omega
