import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1

-- Problem: Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H2.R1.H1.R1.H1
-- Credit: @mijuny

private lemma two_pow_mod5 (n : ℕ) : 2 ^ n % 5 = 2 ^ (n % 4) % 5 := by
  have h4 : 2 ^ 4 % 5 = 1 := by norm_num
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h4, one_pow]
  simp

private lemma two_pow_mod3 (n : ℕ) : 2 ^ n % 3 = 2 ^ (n % 2) % 3 := by
  have h2 : 2 ^ 2 % 3 = 1 := by norm_num
  conv_lhs => rw [← Nat.div_add_mod n 2]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, one_pow]
  simp

private lemma mod8_aux {A B L M : ℕ}
    (hL : L + B = A + 1) (hM : M = A + 1 + B) (h5L : 5 ∣ L)
    (h8A : 8 ∣ A) (h8B : 8 ∣ B) :
    (L / 5) % 8 = 5 ∧ M % 8 = 1 ∧ L % 2 = 1 := by
  obtain ⟨u, rfl⟩ := h8A
  obtain ⟨v, rfl⟩ := h8B
  have hL5 : 5 * (L / 5) = L := Nat.mul_div_cancel' h5L
  exact ⟨by omega, by omega, by omega⟩

private lemma mod5_aux {k A B L M : ℕ}
    (hL : L + B = A + 1) (hM : M = A + 1 + B) (h5L : 5 ∣ L)
    (hA5 : A % 5 = 2 ^ ((2 * k + 1) % 4) % 5)
    (hB5 : B % 5 = 2 ^ ((k + 1) % 4) % 5) :
    (k % 4 = 1 ∧ M % 5 = 3) ∨ (k % 4 = 2 ∧ M % 5 = 1) := by
  have hL5 : L % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp h5L
  have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk4 with h0 | h1 | h2 | h3
  · exfalso
    have ha : (2 * k + 1) % 4 = 1 := by omega
    have hb : (k + 1) % 4 = 1 := by omega
    rw [ha] at hA5; rw [hb] at hB5
    norm_num at hA5 hB5
    omega
  · left
    have ha : (2 * k + 1) % 4 = 3 := by omega
    have hb : (k + 1) % 4 = 2 := by omega
    rw [ha] at hA5; rw [hb] at hB5
    norm_num at hA5 hB5
    exact ⟨h1, by omega⟩
  · right
    have ha : (2 * k + 1) % 4 = 1 := by omega
    have hb : (k + 1) % 4 = 3 := by omega
    rw [ha] at hA5; rw [hb] at hB5
    norm_num at hA5 hB5
    exact ⟨h2, by omega⟩
  · exfalso
    have ha : (2 * k + 1) % 4 = 3 := by omega
    have hb : (k + 1) % 4 = 0 := by omega
    rw [ha] at hA5; rw [hb] at hB5
    norm_num at hA5 hB5
    omega

private lemma mod3_case1 {A B L M : ℕ}
    (hL : L + B = A + 1) (hM : M = A + 1 + B)
    (hA3 : A % 3 = 2) (hB3 : B % 3 = 1) :
    L % 3 = 2 ∧ M % 3 = 1 := by
  exact ⟨by omega, by omega⟩

private lemma mod3_case2 {A B L M : ℕ}
    (hL : L + B = A + 1) (hM : M = A + 1 + B)
    (hA3 : A % 3 = 2) (hB3 : B % 3 = 2) :
    L % 3 = 1 ∧ M % 3 = 2 := by
  exact ⟨by omega, by omega⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro k p hk1 hp hp13
  dsimp only
  intro h5L hpL
  set A := 2 ^ (2 * k + 1)
  set B := 2 ^ (k + 1)
  set L := A + 1 - B
  set M := A + 1 + B
  have hle : B ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL_add : L + B = A + 1 := by dsimp only [L]; omega
  have hM_eq : M = A + 1 + B := rfl
  have hA5 : A % 5 = 2 ^ ((2 * k + 1) % 4) % 5 := two_pow_mod5 _
  have hB5 : B % 5 = 2 ^ ((k + 1) % 4) % 5 := two_pow_mod5 _
  have hmod5 := mod5_aux hL_add hM_eq h5L hA5 hB5
  have hk_ne1 : k ≠ 1 := by
    rintro rfl
    have hL5 : L / 5 = 1 := by dsimp only [L, A, B]; norm_num
    rw [hL5] at hpL
    have := Nat.le_of_dvd (by norm_num) hpL
    omega
  have hk_ne2 : k ≠ 2 := by
    rintro rfl
    have hL5 : L / 5 = 5 := by dsimp only [L, A, B]; norm_num
    rw [hL5] at hpL
    have := Nat.le_of_dvd (by norm_num) hpL
    omega
  have hk5 : 5 ≤ k := by rcases hmod5 with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
  have h8A : 8 ∣ A := by
    have : 2 ^ 3 ∣ 2 ^ (2 * k + 1) := Nat.pow_dvd_pow 2 (by omega)
    simpa [A] using this
  have h8B : 8 ∣ B := by
    have : 2 ^ 3 ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
    simpa [B] using this
  obtain ⟨hL5_8, hM8, hL2⟩ := mod8_aux hL_add hM_eq h5L h8A h8B
  have hcop : Nat.Coprime L M := by
    have hM_diff : M = L + 2 ^ (k + 2) := by
      have hpow : 2 ^ (k + 2) = B + B := by dsimp only [B]; rw [pow_succ]; omega
      omega
    have hcop2 : Nat.Coprime L 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
      omega
    have hcop_pow : Nat.Coprime L (2 ^ (k + 2)) := hcop2.pow_right (k + 2)
    rw [hM_diff, Nat.coprime_comm, add_comm, Nat.coprime_add_self_left, Nat.coprime_comm]
    exact hcop_pow
  have hA3 : A % 3 = 2 := by
    have h := two_pow_mod3 (2 * k + 1)
    have hodd : (2 * k + 1) % 2 = 1 := by omega
    rw [hodd] at h
    simpa [A] using h
  refine ⟨hk5, hcop, hL5_8, hM8, ?_⟩
  rcases hmod5 with ⟨h1, hM5⟩ | ⟨h2, hM5⟩
  · left
    have hB3 : B % 3 = 1 := by
      have h := two_pow_mod3 (k + 1)
      have hev : (k + 1) % 2 = 0 := by omega
      rw [hev] at h
      simpa [B] using h
    obtain ⟨hL3, hM3⟩ := mod3_case1 hL_add hM_eq hA3 hB3
    exact ⟨h1, hM5, hL3, hM3⟩
  · right
    have hk6 : 6 ≤ k := by omega
    have hB3 : B % 3 = 2 := by
      have h := two_pow_mod3 (k + 1)
      have hodd : (k + 1) % 2 = 1 := by omega
      rw [hodd] at h
      simpa [B] using h
    obtain ⟨hL3, hM3⟩ := mod3_case2 hL_add hM_eq hA3 hB3
    exact ⟨h2, hk6, hM5, hL3, hM3⟩
