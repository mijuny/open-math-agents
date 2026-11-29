import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2

-- Problem: Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R3.H2.R2.H1
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2.H1 := by
  intro n p j hp
  have hd : 0 < p ^ j := pow_pos hp j
  have hlt : 2 * n < (2 * (n / p ^ j) + 2) * p ^ j := by
    have hdiv := Nat.div_add_mod n (p ^ j)
    have hmod := Nat.mod_lt n hd
    nlinarith
  have hdiv_lt : 2 * n / p ^ j < 2 * (n / p ^ j) + 2 := (Nat.div_lt_iff_lt_mul hd).mpr hlt
  omega
