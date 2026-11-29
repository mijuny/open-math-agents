import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R2

-- Problem: Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R2.H3
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R2.H3 := by
  intro a ha
  have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hndvd : ¬ 2 ∣ 1 + 2 ^ a := by
    intro hd
    have h1 : 2 ∣ (1 + 2 ^ a) - 2 ^ a := Nat.dvd_sub hd h2pow
    simp at h1
  refine ⟨Nat.factorization_eq_zero_of_not_dvd hndvd, ?_⟩
  obtain ⟨k, hk⟩ := h2pow
  exact ⟨k, by omega⟩
