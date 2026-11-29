import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3

-- Problem: Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R3.H1
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro n p j hp
  have hd : 0 < p ^ j := pow_pos hp j
  rw [Nat.le_div_iff_mul_le hd]
  have h1 : n / p ^ j * p ^ j ≤ n := Nat.div_mul_le_self n (p ^ j)
  linarith
