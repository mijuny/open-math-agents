import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R2

-- Problem: Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R1.H2.R2.H3
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R2.H3 := by
  intro n p L hp hn hdvd j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  have hdj : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjL).trans hdvd
  obtain ⟨k, hk⟩ := hdj
  have hk_pos : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
    · omega
  have hpj2 : 2 ≤ p ^ j := by
    have : 2 ≤ p := hp.two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  have hmod : n % p ^ j = p ^ j - 1 := by
    have hn_eq : n = p ^ j * (k - 1) + (p ^ j - 1) := by
      have : p ^ j * (k - 1) + p ^ j = p ^ j * k := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hk_pos]
      omega
    rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega
