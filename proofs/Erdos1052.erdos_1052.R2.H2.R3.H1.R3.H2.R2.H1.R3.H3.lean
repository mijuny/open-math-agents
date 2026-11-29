import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R3

-- Problem: Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R3.H3
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R3.H3 := by
  intro a p r ha hp hr hne hdvd
  have h2a_odd : ¬ 2 ∣ 2 ^ a + 1 := by
    intro hd
    have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ (2 ^ a + 1) - 2 ^ a := Nat.dvd_sub hd h2p
    simp at h1
  have hp_ne2 : p ≠ 2 := fun h => h2a_odd ((dvd_mul_right 2 r).trans (h ▸ hdvd))
  have hr_ne2 : r ≠ 2 := fun h => h2a_odd ((dvd_mul_left 2 p).trans (h ▸ hdvd))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hdvd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases le_total p r with hpr | hrp
  · rw [min_eq_left hpr, sq]
    have hlt : p < r := lt_of_le_of_ne hpr hne
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by omega)) hle
  · rw [min_eq_right hrp, sq]
    have hlt : r < p := lt_of_le_of_ne hrp hne.symm
    have : r * r < r * p := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    rw [mul_comm r p] at this
    exact lt_of_lt_of_le this hle
