import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1

-- Problem: Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @mijuny

private lemma carry_of_digit_ge {n p j : ℕ} (hp : 0 < p) (hj : 1 ≤ j)
    (h : p ≤ 2 * (n / p ^ (j - 1) % p)) : p ^ j ≤ 2 * (n % p ^ j) := by
  set a := p ^ (j - 1)
  have ha : 0 < a := pow_pos hp (j - 1)
  have hpj : p ^ j = a * p := by
    dsimp only [a]
    rw [← pow_succ, Nat.sub_add_cancel hj]
  have hmod_ge : a * (n / a % p) ≤ n % (a * p) := by
    have h1 := Nat.div_add_mod n a
    have h2 := Nat.div_add_mod (n / a) p
    have hr1 := Nat.mod_lt n ha
    have hr2 := Nat.mod_lt (n / a) hp
    have hrem_lt : a * (n / a % p) + n % a < a * p := by nlinarith
    have hn_eq : n = a * p * (n / a / p) + (a * (n / a % p) + n % a) := by
      calc n = a * (n / a) + n % a := h1.symm
        _ = a * (p * (n / a / p) + n / a % p) + n % a := by rw [h2]
        _ = a * p * (n / a / p) + (a * (n / a % p) + n % a) := by ring
    have hmod_eq : n % (a * p) = a * (n / a % p) + n % a := by
      conv_lhs => rw [hn_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    omega
  rw [hpj]
  nlinarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro n p hp _
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
  have hc := carry_of_digit_ge hp.pos hj.1.1 hj.2
  have hle : p ^ j ≤ 2 * n := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  exact ⟨⟨hj.1.1, Nat.le_log_of_pow_le hp.one_lt hle⟩, hj.2⟩
