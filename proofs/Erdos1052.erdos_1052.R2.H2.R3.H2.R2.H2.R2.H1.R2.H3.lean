import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2

-- Problem: Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.H1.R2.H3
-- Credit: @mijuny; uses divisor-sum lemmas from OMA.R_Erdos1052_erdos_1052_R2 (@ubuwaits, @adammcarter)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2_H1_R2.H3 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  refine ⟨hpos, ?_⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hsum
