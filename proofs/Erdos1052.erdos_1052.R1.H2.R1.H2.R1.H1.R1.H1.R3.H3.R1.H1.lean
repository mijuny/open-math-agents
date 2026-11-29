import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H3_R1

-- Problem: Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H3.R1.H1
-- Credit: @mijuny; Lucas primality certificates for F7/F8 prime factors adapted from @adammcarter

private lemma zmod_ne_one {p a : ℕ} (h : a % p ≠ 1) (hp : 1 < p) : (a : ZMod p) ≠ 1 := by
  haveI : Fact (1 < p) := ⟨hp⟩
  intro heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact h hval

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]
    reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]
    reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 = ((116503103764642 : ℕ) : ZMod 116503103764643) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 = ((10593569056013 : ℕ) : ZMod 116503103764643) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 = ((12829831376547 : ℕ) : ZMod 116503103764643) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 = ((65489195555553 : ℕ) : ZMod 116503103764643) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]
    reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 = ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 = ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)

private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]
    reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)

private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]
    reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 = ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num) (by norm_num)

private lemma dvd_two_pow_add_one_of_odd_mul {d m q : ℕ}
    (hq : q ∣ 2 ^ d + 1) (hm : m % (2 * d) = d) : q ∣ 2 ^ m + 1 := by
  have hm_eq : m = d * (2 * (m / (2 * d)) + 1) := by
    have hdm := Nat.div_add_mod m (2 * d)
    rw [hm] at hdm
    linarith
  rw [hm_eq, pow_mul]
  have hodd : Odd (2 * (m / (2 * d)) + 1) := ⟨m / (2 * d), rfl⟩
  exact hq.trans (by simpa [one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ d) 1)

private lemma prod_primes_not_dvd_sq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {r : ℕ} (hr : r.Prime) : ¬ r ^ 2 ∣ ∏ p ∈ P, p := by
  by_cases hrP : r ∈ P
  · rw [← Finset.mul_prod_erase P (fun p => p) hrP, sq]
    intro hd
    have hd2 : r ∣ ∏ p ∈ P.erase r, p := (mul_dvd_mul_iff_left hr.ne_zero).mp hd
    obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hd2
    have hqp : q.Prime := hP q (Finset.mem_of_mem_erase hq)
    have hqr : r = q := (Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq
    exact (Finset.mem_erase.mp hq).1 hqr.symm
  · intro hd
    have hr1 : r ∣ ∏ p ∈ P, p := (dvd_pow_self r (by norm_num : 2 ≠ 0)).trans hd
    obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hr1
    have hqp : q.Prime := hP q hq
    have hqr : r = q := (Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq
    exact hrP (hqr ▸ hq)

private lemma force_mem_kernel {m K K' q : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hE : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hN : ∀ z ∈ N, 2100 ≤ z)
    (h5P : 5 ∈ P)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : q % 3 = 2)
    (hq_dvd : q ∣ 2 ^ m + 1) : q ∈ N := by
  have hq_not_P : q ∉ P := by
    intro hqP
    have h5_er : 5 ∈ P.erase q := Finset.mem_erase.mpr ⟨hq5.symm, h5P⟩
    have hsplit : ∏ p ∈ P, (p + 1) = (q + 1) * ((5 + 1) * ∏ p ∈ (P.erase q).erase 5, (p + 1)) := by
      rw [← Finset.mul_prod_erase P (fun p => p + 1) hqP,
        ← Finset.mul_prod_erase (P.erase q) (fun p => p + 1) h5_er]
    have h3q : 3 ∣ q + 1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have h35 : 3 ∣ 5 + 1 := by norm_num
    have h9_prod : 3 ^ 2 ∣ ∏ p ∈ P, (p + 1) := by
      rw [hsplit, ← mul_assoc, sq]
      exact dvd_mul_of_dvd_left (mul_dvd_mul h3q h35) _
    have h9_rhs : 3 ^ 2 ∣ 2 ^ (m + 1) * K * ∏ p ∈ P, p := by
      rw [← hE]
      exact dvd_mul_of_dvd_right h9_prod _
    have hcop2 : Nat.Coprime (3 ^ 2) (2 ^ (m + 1)) := by
      have : Nat.Coprime 3 2 := by norm_num
      exact (this.pow_left 2).pow_right (m + 1)
    have h9_KP : 3 ^ 2 ∣ K * ∏ p ∈ P, p := by
      rw [mul_assoc] at h9_rhs
      exact hcop2.dvd_of_dvd_mul_left h9_rhs
    have h3K : 3 ∣ K := by
      by_contra h3nK
      have hcop3K : Nat.Coprime 3 K := Nat.prime_three.coprime_iff_not_dvd.mpr h3nK
      have hcop9K : Nat.Coprime (3 ^ 2) K := hcop3K.pow_left 2
      have h9P : 3 ^ 2 ∣ ∏ p ∈ P, p := hcop9K.dvd_of_dvd_mul_left h9_KP
      exact prod_primes_not_dvd_sq (fun p hp => (hP p hp).1) Nat.prime_three h9P
    have h3N : 3 ∈ N := hK 3 Nat.prime_three h3K
    have := hN 3 h3N
    omega
  have hq_rhs : q ∣ 2 ^ (m + 1) * K * ∏ p ∈ P, p := by
    rw [← hE]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq_dvd _) _
  have hq_not_2 : ¬ q ∣ 2 ^ (m + 1) := fun hd =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
  have hq_not_Pprod : ¬ q ∣ ∏ p ∈ P, p := by
    intro hd
    obtain ⟨r, hrP, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
    have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hP r hrP).1).mp hqr
    exact hq_not_P (hreq ▸ hrP)
  rcases hq.dvd_mul.mp hq_rhs with hq2K | hqPprod
  · rcases hq.dvd_mul.mp hq2K with hq2p | hqK
    · exact absurd hq2p hq_not_2
    · exact hK q hq hqK
  · exact absurd hqPprod hq_not_Pprod

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H3_R1.H1 := by
  intro m K K' N P hP hK hE hN h5P
  refine ⟨?_, ?_⟩
  · intro hm128
    have hd128 : 59649589127497217 ∣ 2 ^ 128 + 1 := by norm_num
    have hd : 59649589127497217 ∣ 2 ^ m + 1 :=
      dvd_two_pow_add_one_of_odd_mul hd128 hm128
    exact force_mem_kernel hP hK hE hN h5P prime_59649589127497217
      (by norm_num) (by norm_num) (by norm_num) hd
  · intro hm256
    have hd256 : 1238926361552897 ∣ 2 ^ 256 + 1 := by
      have hz : ((2 ^ 256 + 1 : ℕ) : ZMod 1238926361552897) = 0 := by
        push_cast; reduce_mod_char
      exact (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hd : 1238926361552897 ∣ 2 ^ m + 1 :=
      dvd_two_pow_add_one_of_odd_mul hd256 hm256
    exact force_mem_kernel hP hK hE hN h5P prime_1238926361552897
      (by norm_num) (by norm_num) (by norm_num) hd
