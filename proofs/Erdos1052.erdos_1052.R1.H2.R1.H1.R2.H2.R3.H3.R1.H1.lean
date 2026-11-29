import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1

-- Problem: Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1.H1
-- Credit: @mijuny

private lemma pow_one_add_mul_one_sub_le_one (a : ℚ) (ha : 0 ≤ a) :
    ∀ k : ℕ, (1 + a) ^ k * (1 - (k : ℚ) * a) ≤ 1
  | 0 => by simp
  | k + 1 => by
    have ih := pow_one_add_mul_one_sub_le_one a ha k
    have hpow_nn : 0 ≤ (1 + a) ^ k := by positivity
    have hstep : (1 + a) * (1 - ((k + 1 : ℕ) : ℚ) * a) ≤ 1 - (k : ℚ) * a := by
      push_cast
      nlinarith [sq_nonneg a]
    calc (1 + a) ^ (k + 1) * (1 - ((k + 1 : ℕ) : ℚ) * a)
        = (1 + a) ^ k * ((1 + a) * (1 - ((k + 1 : ℕ) : ℚ) * a)) := by ring
      _ ≤ (1 + a) ^ k * (1 - (k : ℚ) * a) := mul_le_mul_of_nonneg_left hstep hpow_nn
      _ ≤ 1 := ih

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H1 := by
  intro K
  refine ⟨128 + 2100 * (K + 3) * (K + 1), ?_⟩
  intro S hSne hScard hnot
  by_contra hall
  push Not at hall
  apply hnot
  have h128 : ∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q := fun q hq => by
    have hgt := hall q hq
    have hmul : K + 3 ≤ 2100 * (K + 3) * (K + 1) := by nlinarith
    omega
  refine ⟨h128, ?_⟩
  set a : ℚ := 1 / (2097 * ((K : ℚ) + 1))
  have ha_pos : 0 < a := by positivity
  have hterm : ∀ q ∈ S, ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) ≤ 1 + a := by
    intro q hq
    have hgt : 128 + 2100 * (K + 3) * (K + 1) < q := hall q hq
    have hden_pos : (0 : ℚ) < (q : ℚ) - 2 - (S.card : ℚ) := by
      have : S.card + 3 ≤ q := (h128 q hq).2
      have hq_cast : ((S.card : ℚ) + 3) ≤ (q : ℚ) := by exact_mod_cast this
      linarith
    rw [div_le_iff₀ hden_pos]
    have hq_cast : (128 + 2100 * (K + 3) * (K + 1) : ℚ) < (q : ℚ) := by
      exact_mod_cast hgt
    have hS_cast : (S.card : ℚ) ≤ (K : ℚ) := by exact_mod_cast hScard
    have hK_nn : (0 : ℚ) ≤ (K : ℚ) := by positivity
    have hden2 : (0 : ℚ) < 2097 * ((K : ℚ) + 1) := by positivity
    have hdiff : ((S.card : ℚ) + 3) ≤ a * ((q : ℚ) - 2 - (S.card : ℚ)) := by
      dsimp only [a]
      rw [one_div_mul_eq_div, le_div_iff₀ hden2]
      nlinarith
    linarith
  have hprod_le : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ (1 + a) ^ S.card := by
    calc ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))
        ≤ ∏ _q ∈ S, (1 + a) := Finset.prod_le_prod (fun q hq => by
          have hden_pos : (0 : ℚ) < (q : ℚ) - 2 - (S.card : ℚ) := by
            have : S.card + 3 ≤ q := (h128 q hq).2
            have hq_cast : ((S.card : ℚ) + 3) ≤ (q : ℚ) := by exact_mod_cast this
            linarith
          positivity) hterm
      _ = (1 + a) ^ S.card := by rw [Finset.prod_const]
  have hpow_le : (1 + a) ^ S.card ≤ (1 + a) ^ K :=
    pow_le_pow_right₀ (by linarith) hScard
  have hbern := pow_one_add_mul_one_sub_le_one a ha_pos.le K
  have h1sub_pos : (0 : ℚ) < 1 - (K : ℚ) * a := by
    dsimp only [a]
    have hden2 : (0 : ℚ) < 2097 * ((K : ℚ) + 1) := by positivity
    have hK_nn : (0 : ℚ) ≤ (K : ℚ) := by positivity
    rw [mul_one_div, sub_pos, div_lt_one hden2]
    nlinarith
  have h1sub_ge : (2096 : ℚ) / 2097 ≤ 1 - (K : ℚ) * a := by
    dsimp only [a]
    have hden2 : (0 : ℚ) < 2097 * ((K : ℚ) + 1) := by positivity
    have hK_nn : (0 : ℚ) ≤ (K : ℚ) := by positivity
    have hka : (K : ℚ) * (1 / (2097 * ((K : ℚ) + 1))) ≤ 1 / 2097 := by
      rw [mul_one_div, div_le_div_iff₀ hden2 (by norm_num : (0 : ℚ) < 2097)]
      nlinarith
    linarith
  have hbound : (1 + a) ^ K ≤ 2101 / 2097 := by
    have hpow_nn : (0 : ℚ) ≤ (1 + a) ^ K := by positivity
    have hmul : (1 + a) ^ K * (2096 / 2097 : ℚ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1sub_ge hpow_nn).trans hbern
    linarith
  exact hprod_le.trans (hpow_le.trans hbound)
