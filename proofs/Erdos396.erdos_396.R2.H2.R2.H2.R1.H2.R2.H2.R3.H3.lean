import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3

-- Problem: Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R3.H3
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3.H3 := by
  intro n p j hp hn hc
  have hle : p ^ j ≤ 2 * n := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  exact Nat.le_log_of_pow_le hp.one_lt hle
