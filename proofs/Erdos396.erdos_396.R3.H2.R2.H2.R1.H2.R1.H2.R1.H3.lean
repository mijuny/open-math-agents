import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1

-- Problem: Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R1.H2.R1.H3
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro n p j hp
  have hd : 0 < p ^ j := pow_pos hp j
  have hdiv := Nat.div_add_mod n (p ^ j)
  have hmod := Nat.mod_lt n hd
  rw [Nat.le_div_iff_mul_le hd]
  constructor <;> intro h <;> nlinarith
