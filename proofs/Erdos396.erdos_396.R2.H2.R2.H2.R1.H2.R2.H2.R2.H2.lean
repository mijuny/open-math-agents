import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2

-- Problem: Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R2.H2
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2.H2 := by
  intro n p j _ _ hc
  exact hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
