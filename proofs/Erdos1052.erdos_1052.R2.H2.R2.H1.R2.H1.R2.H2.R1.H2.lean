import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1

-- Problem: Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R2.H2.R1.H2
-- Credit: @mijuny; uses divisor-sum lemmas from OMA.R_Erdos1052_erdos_1052_R2 (@ubuwaits, @adammcarter)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1.H2 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hsum
