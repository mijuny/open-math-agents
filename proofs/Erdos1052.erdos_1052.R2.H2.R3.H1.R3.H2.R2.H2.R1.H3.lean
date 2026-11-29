import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1

-- Problem: Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H2.R1.H3
-- Credit: @mijuny

private lemma two_mul_le_one_add_of_odd_dvd {p y : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hy : y.Prime) (hy3 : 3 ≤ y) (hdvd : y ∣ 1 + p) :
    2 * y ≤ 1 + p := by
  have hp_odd := hp.odd_of_ne_two (by omega)
  have h2_dvd : 2 ∣ 1 + p := by obtain ⟨k, hk⟩ := hp_odd; exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 y := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hy).mp hd; omega
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2_dvd hdvd)

private lemma reflTransGen_ge {R : ℕ → ℕ → Prop} (hdec : ∀ x y, R x y → y < x)
    {a b : ℕ} (h : Relation.ReflTransGen R a b) : b ≤ a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hxy ih => exact le_trans (le_of_lt (hdec _ _ hxy)) ih

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H3 := by
  intro S r p q hr hp hq hq7 hqp hpr hpd hS hreach
  have hstep : ∃ y, y ∈ S ∧ y < p ∧ y ∣ 1 + p ∧ q ≤ y := by
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact absurd hqp (lt_irrefl _)
    | @head a b hab hbc =>
      have hle : q ≤ b := reflTransGen_ge (fun _ _ h => h.2.1) hbc
      exact ⟨b, hab.1, hab.2.1, hab.2.2, hle⟩
  obtain ⟨y, hyS, hyp, hydvd, hqy⟩ := hstep
  obtain ⟨hyp_prime, hy3⟩ := hS y hyS
  have h2y : 2 * y ≤ 1 + p := two_mul_le_one_add_of_odd_dvd hp (by omega) hyp_prime hy3 hydvd
  have h2q : 2 * q ≤ 1 + p := by omega
  have hp13 : 13 ≤ p := by omega
  have h2p : 2 * p ≤ 1 + r := two_mul_le_one_add_of_odd_dvd hr (by omega) hp (by omega) hpd
  have hr25 : 25 ≤ r := by omega
  have hr29 : 29 ≤ r := by
    by_contra hlt
    have hr_le : r ≤ 28 := by omega
    interval_cases r <;> norm_num at hr
  exact ⟨h2q, hp13, h2p, hr29⟩
