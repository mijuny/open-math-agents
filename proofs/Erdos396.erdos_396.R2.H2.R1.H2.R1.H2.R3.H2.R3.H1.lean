import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro n p j hp
  exact (Nat.le_div_iff_mul_le (pow_pos hp j)).mpr (by
    have h := Nat.div_mul_le_self n (p ^ j)
    nlinarith)
