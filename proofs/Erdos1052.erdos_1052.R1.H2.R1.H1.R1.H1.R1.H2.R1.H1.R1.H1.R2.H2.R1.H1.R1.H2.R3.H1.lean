import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R3
import Mathlib

namespace W22F78430

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open Finset
open scoped BigOperators

private def witness : ℕ → ℕ
  | 129 => 3
  | 141 => 3
  | 145 => 5
  | 147 => 3
  | 159 => 3
  | 171 => 3
  | 175 => 5
  | 177 => 3
  | 183 => 3
  | 187 => 11
  | 189 => 3
  | 213 => 3
  | 225 => 3
  | 231 => 3
  | 235 => 5
  | 243 => 3
  | 247 => 13
  | 253 => 11
  | 289 => 17
  | 291 => 3
  | 295 => 5
  | 309 => 3
  | 343 => 7
  | 355 => 5
  | 369 => 3
  | 375 => 3
  | 427 => 7
  | 451 => 11
  | 469 => 7
  | 471 => 3
  | 495 => 3
  | 507 => 3
  | 583 => 11
  | 589 => 19
  | 591 => 3
  | 681 => 3
  | 687 => 3
  | 711 => 3
  | 729 => 3
  | 805 => 5
  | 855 => 3
  | 889 => 7
  | 903 => 3
  | 943 => 23
  | 945 => 3
  | 1015 => 5
  | 1167 => 3
  | 1179 => 3
  | 1269 => 3
  | 1533 => 3
  | 1711 => 29
  | 1887 => 3
  | 2031 => 3
  | 2241 => 3
  | 2353 => 13
  | 2359 => 7
  | 2781 => 3
  | 2793 => 3
  | 2949 => 3
  | 3423 => 3
  | 4065 => 3
  | 4707 => 3
  | 4921 => 7
  | _ => 1

private def compositeWitness (n : ℕ) : Prop :=
  1 < witness n ∧ witness n < n ∧ witness n ∣ n

private instance (n : ℕ) : Decidable (compositeWitness n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma not_prime_of_witness {n : ℕ} (h : compositeWitness n) : ¬ n.Prime := by
  intro hp
  obtain ⟨h1, hlt, hd⟩ := h
  rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega

private def v3c (r : ℕ) : ℕ :=
  if 27 ∣ r + 1 then 3 else if 9 ∣ r + 1 then 2 else if 3 ∣ r + 1 then 1 else 0

private lemma pow3_v3c_dvd (r : ℕ) : 3 ^ (v3c r) ∣ r + 1 := by
  dsimp [v3c]
  split_ifs with h27 h9 h3
  · exact h27
  · exact h9
  · simpa using h3
  · simp

private def Bfn (x : ℕ) : ℚ := ((x : ℚ) + 1) / ((x : ℚ) - 1)

private def effW (mp : ℕ → ℕ) (T0 : Finset ℕ) (r : ℕ) : ℚ :=
  (((r : ℚ) + 1) / r) * (if ∃ s ∈ T0, r ∣ s + 1 then 1 else Bfn (mp r)) *
    ((65 : ℚ) / 66) ^ (v3c r)

private def effConst (mp : ℕ → ℕ) (r : ℕ) : ℚ :=
  (((r : ℚ) + 1) / r) * Bfn (mp r) * ((65 : ℚ) / 66) ^ (v3c r)

private lemma Bfn_ge_one {m : ℕ} (hm : 4 ≤ m) : 1 ≤ Bfn m := by
  dsimp [Bfn]
  have hm' : (4 : ℚ) ≤ m := by exact_mod_cast hm
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma effW_nonneg (mp : ℕ → ℕ) (T0 : Finset ℕ) (r : ℕ) (hm : 4 ≤ mp r) :
    0 ≤ effW mp T0 r := by
  dsimp [effW]
  have hB : 0 ≤ (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r)) := by
    split_ifs
    · norm_num
    · linarith [Bfn_ge_one hm]
  have hr : 0 ≤ ((r : ℚ) + 1) / r := by positivity
  exact mul_nonneg (mul_nonneg hr hB) (by positivity)

private lemma effW_le_const (mp : ℕ → ℕ) (T0 : Finset ℕ) (r : ℕ) (hm : 4 ≤ mp r) :
    effW mp T0 r ≤ effConst mp r := by
  dsimp [effW, effConst]
  have hB : (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r)) ≤ Bfn (mp r) := by
    split_ifs
    · exact Bfn_ge_one hm
    · exact le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity)

private lemma effW_hasPar (mp : ℕ → ℕ) (T0 : Finset ℕ) (r : ℕ) (hpar : ∃ s ∈ T0, r ∣ s + 1) :
    effW mp T0 r = (((r : ℚ) + 1) / r) * ((65 : ℚ) / 66) ^ (v3c r) := by
  dsimp [effW]
  rw [if_pos hpar, mul_one]

private lemma prod_subset_le_prod_max (mp : ℕ → ℕ) (T0 S U : Finset ℕ) (hsub : S ⊆ U)
    (hm : ∀ r ∈ U, 4 ≤ mp r) :
    ∏ r ∈ S, effW mp T0 r ≤ ∏ r ∈ U, max 1 (effConst mp r) := by
  have h1 : ∏ r ∈ S, effW mp T0 r ≤ ∏ r ∈ S, max 1 (effConst mp r) := by
    refine Finset.prod_le_prod (fun r hr => effW_nonneg mp T0 r (hm r (hsub hr))) ?_
    intro r hr
    exact (effW_le_const mp T0 r (hm r (hsub hr))).trans (le_max_right 1 _)
  exact h1.trans (Finset.prod_le_prod_of_subset_of_one_le hsub
    (fun _ _ => by positivity) (fun _ _ _ => le_max_left 1 _))

private lemma two_pow_add_one_mod_nine (p : ℕ) (hp : p % 6 = 5) : (2 ^ p + 1) % 9 = 6 := by
  have h : p = 6 * (p / 6) + 5 := by omega
  rw [h, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma prime_factor_order (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hd : q ∣ 2 ^ p + 1) : 2 * p ∣ q - 1 := by
  haveI := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    omega
  have hz : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod q) ^ p = -1 := by linear_combination hz
  have hone : (2 : ZMod q) ^ (2 * p) = 1 := by rw [pow_mul', hneg]; norm_num
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hm1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    exact h2ne (by linear_combination -h)
  have hdvd : orderOf (2 : ZMod q) ∣ 2 * p := orderOf_dvd_of_pow_eq_one hone
  have hndp : ¬ orderOf (2 : ZMod q) ∣ p := by
    intro h
    have := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hneg] at this
    exact hm1 this
  have hpow := pow_orderOf_eq_one (2 : ZMod q)
  have hd2p : orderOf (2 : ZMod q) = 2 * p := by
    obtain ⟨y, z, hy, hz', hyz⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hy with h1 | h1
    · subst h1; rw [one_mul] at hyz; exact absurd (hyz ▸ hz') hndp
    · subst h1
      rcases (Nat.dvd_prime hp).mp hz' with h2 | h2
      · subst h2; exfalso; rw [← hyz] at hpow
        have h3z : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hpow
        rw [ZMod.natCast_eq_zero_iff] at h3z
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3z)
      · rw [← hyz, h2]
  have := ZMod.orderOf_dvd_card_sub_one h2ne
  rwa [hd2p] at this

private theorem backbone_bound {p k : ℕ} (hp : p.Prime) (h400 : 400 < p) (hp3 : p % 3 = 2)
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r))
    (mp : ℕ → ℕ)
    (hmp4 : ∀ c ∈ T.filter (· ≤ 127), 4 ≤ mp c)
    (hmp_lb : ∀ l ∈ T.filter (fun r => ¬ r ≤ 127), l.Prime → ¬ 3 ∣ l + 1 →
      ∀ c ∈ T.filter (· ≤ 127), c ∣ l + 1 → mp c ≤ l) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ r ∈ T, c ∣ r + 1 → c ∈ T) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ r ∈ T, ∀ r' ∈ T, c ∣ r + 1 → c ∣ r' + 1 → r = r') ∧
    ((9 : ℚ) / 8) ^ k * (4096 / 4097) ≤
      (2048 / 2047) * (402 / 401) * ((66 : ℚ) / 65) ^ (2 * k - 2) *
        ∏ r ∈ T.filter (· ≤ 127), effW mp (T.filter (· ≤ 127)) r := by
  have primes : ∀ q ∈ T, q.Prime ∧ q ≠ 2 := fun q h =>
    ⟨(hT q h).1, by have := (hT q h).2.1; omega⟩
  have exc : ∀ c : ℕ, c.Prime → c ∣ 9 ^ k → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul] at hd
    exact prime_dvd_prime_pow Nat.prime_three c hc hd
  have E' : (2 ^ p + 1) * 2 ^ (3 * k + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p + 1) * 9 ^ k * (∏ r ∈ T, r) := by
    calc _ = 2 ^ (3 * k + 1) * ((2 ^ p + 1) * (∏ r ∈ T, (r + 1))) := by ring
      _ = _ := by
        rw [E, ← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add]
        congr 3
        omega
  obtain ⟨S1, S_seed, S_inj, _, _, _, _, _⟩ := facts primes exc E'
  have hclosed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ r ∈ T, c ∣ r + 1 → c ∈ T :=
    fun c hc hc2 hc3 r hr hd => S1 c hc hc2 (by simp [hc3]) r hr hd
  have huniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ r ∈ T, ∀ r' ∈ T, c ∣ r + 1 → c ∣ r' + 1 → r = r' :=
    fun c hc hc2 hc3 r hr r' hr' d1 d2 => S_inj c hc hc2 (by simp [hc3]) r hr r' hr' d1 d2
  refine ⟨hclosed, huniq, ?_⟩
  classical
  -- Seed prime q >= 803 with 3 | q + 1
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3s : 3 ∣ 2 ^ p + 1 := three_dvd_two_pow_add_one hodd
  have h9m := two_pow_add_one_mod_nine p (by omega)
  obtain ⟨q, hqP, hqd, hq3m⟩ := exists_prime_mod3 ((2 ^ p + 1) / 3) (by omega)
  have hq_seed : q ∣ 2 ^ p + 1 := hqd.trans (Nat.div_dvd_of_dvd h3s)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
    omega
  have hqne3 : q ≠ 3 := by omega
  have hqT : q ∈ T := S_seed q hqP hq2 (by simp [hqne3]) hq_seed
  have hq803 : 803 ≤ q := by
    have h2p := prime_factor_order p q hp hqP hqne3 hq_seed
    have := Nat.le_of_dvd (by have := hqP.two_le; omega) h2p
    omega
  -- Lower bound on prod (r+1)/r
  --Child map
  have hprod_lb : ((9 : ℚ) / 8) ^ k * (4096 / 4097) ≤ ∏ r ∈ T, (((r : ℚ) + 1) / r) := by
    have hposT : (0 : ℚ) < ∏ r ∈ T, (r : ℚ) :=
      Finset.prod_pos fun r hr => by have := (hT r hr).2.1; positivity
    have hcast : ((2 : ℚ) ^ p + 1) * (∏ r ∈ T, ((r : ℚ) + 1)) =
        (2 : ℚ) ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, (r : ℚ)) := by
      have hc := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at hc
      exact hc
    have hrat_prod : ∏ r ∈ T, (((r : ℚ) + 1) / r) =
        (∏ r ∈ T, ((r : ℚ) + 1)) / (∏ r ∈ T, (r : ℚ)) := by
      rw [← Finset.prod_div_distrib]
    have hp_pow : (2 : ℚ) ^ p = (2 : ℚ) ^ (p - 3 * k) * 8 ^ k := by
      have hp_eq : p = (p - 3 * k) + 3 * k := by omega
      conv_lhs => rw [hp_eq, pow_add]
      rw [show (8 : ℚ) ^ k = (2 : ℚ) ^ (3 * k) by rw [pow_mul]; norm_num]
    have h4096 : (4096 : ℚ) ≤ (2 : ℚ) ^ p := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ p by omega)
    have heq2 : ((9 : ℚ) / 8) ^ k * (2 : ℚ) ^ p = (2 : ℚ) ^ (p - 3 * k) * 9 ^ k := by
      rw [hp_pow, div_pow]
      have h8ne : (8 : ℚ) ^ k ≠ 0 := by positivity
      field_simp
    have h2p_pos : (0 : ℚ) < (2 : ℚ) ^ p + 1 := by positivity
    have hmul_eq : ((9 : ℚ) / 8) ^ k * (4096 / 4097) * (∏ r ∈ T, (r : ℚ)) =
        (((9 : ℚ) / 8) ^ k * (∏ r ∈ T, (r : ℚ)) * 4096) / 4097 := by ring
    rw [hrat_prod, le_div_iff₀ hposT, hmul_eq, div_le_iff₀ (by norm_num : (0 : ℚ) < 4097)]
    refine le_of_mul_le_mul_right ?_ h2p_pos
    have hstep : 4096 * ((2 : ℚ) ^ p + 1) ≤ 4097 * (2 : ℚ) ^ p := by linarith
    have hnonneg : 0 ≤ ((9 : ℚ) / 8) ^ k * (∏ r ∈ T, (r : ℚ)) := by positivity
    calc ((9 : ℚ) / 8) ^ k * (∏ r ∈ T, (r : ℚ)) * 4096 * ((2 : ℚ) ^ p + 1)
        = ((9 : ℚ) / 8) ^ k * (∏ r ∈ T, (r : ℚ)) * (4096 * ((2 : ℚ) ^ p + 1)) := by ring
      _ ≤ ((9 : ℚ) / 8) ^ k * (∏ r ∈ T, (r : ℚ)) * (4097 * (2 : ℚ) ^ p) :=
          mul_le_mul_of_nonneg_left hstep hnonneg
      _ = (((9 : ℚ) / 8) ^ k * (2 : ℚ) ^ p) * (∏ r ∈ T, (r : ℚ)) * 4097 := by ring
      _ = ((2 : ℚ) ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, (r : ℚ))) * 4097 := by rw [heq2]
      _ = ((2 : ℚ) ^ p + 1) * (∏ r ∈ T, ((r : ℚ) + 1)) * 4097 := by rw [← hcast]
      _ = (∏ r ∈ T, ((r : ℚ) + 1)) * 4097 * ((2 : ℚ) ^ p + 1) := by ring
  -- Split T into T0 and T1
  set T0 := T.filter (· ≤ 127)
  set T1 := T.filter (fun r => ¬ r ≤ 127)
  have hsplitT : (∏ r ∈ T0, (((r : ℚ) + 1) / r)) * (∏ r ∈ T1, (((r : ℚ) + 1) / r)) =
      ∏ r ∈ T, (((r : ℚ) + 1) / r) :=
    Finset.prod_filter_mul_prod_filter_not T (· ≤ 127) (fun r => ((r : ℚ) + 1) / r)
  -- Child map g on 3
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hg1_ne : ∀ r ∈ T1, g r ∈ T1 → g r ≠ 1 := by
    intro r _ hgr h1
    have := (Finset.mem_filter.mp hgr).2
    omega
  have hpath1 : ∏ r ∈ T1, (((r : ℚ) + 1) / r) ≤
      ∏ l ∈ T1.filter (fun l => g l ∉ T1), Bfn l := by
    have heq1 : ∏ r ∈ T1, (((r : ℚ) + 1) / r) = ∏ r ∈ T1, (1 + 1 / (r : ℚ)) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrp := (hT r (Finset.mem_filter.mp hr).1).1.pos
      have : (0 : ℚ) < r := by exact_mod_cast hrp
      field_simp
    rw [heq1]
    exact path_bound g Bfn T1.card T1 rfl
      (fun r hr => (hT r (Finset.mem_filter.mp hr).1).1.pos)
      (fun r hr hgr => by
        have hc := (hg r).2.2.1 (hg1_ne r hr hgr)
        have hrP := primes r (Finset.mem_filter.mp hr).1
        have := two_mul_le hc.1 hc.2.1 hrP.1 hrP.2 (hg r).1
        have := hc.1.two_le
        omega)
      (fun r hr r' hr' hgr he => by
        have hc := (hg r).2.2.1 (hg1_ne r hr hgr)
        exact S_inj (g r) hc.1 hc.2.1 hc.2.2 r (Finset.mem_filter.mp hr).1
          r' (Finset.mem_filter.mp hr').1 (hg r).1 (he ▸ (hg r').1))
      (fun r hr => one_add_le_B (hT r (Finset.mem_filter.mp hr).1).1.two_le)
      (fun r hr hgr => by
        have hc := (hg r).2.2.1 (hg1_ne r hr hgr)
        have hrP := primes r (Finset.mem_filter.mp hr).1
        exact B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 hrP.1 hrP.2 (hg r).1))
  set L1 := T1.filter (fun l => g l ∉ T1)
  set S3 := L1.filter (fun l => 3 ∣ l + 1)
  set Lrem := L1.filter (fun l => ¬ 3 ∣ l + 1)
  have hBfn_nonneg_T1 : ∀ l ∈ T1, 0 ≤ Bfn l := by
    intro l hl
    have := (Finset.mem_filter.mp hl).2
    dsimp [Bfn]
    have h128 : (128 : ℚ) ≤ l := by exact_mod_cast (show 128 ≤ l by omega)
    exact div_nonneg (by linarith) (by linarith)
  -- 3-adic budget on T0 and W subseteq T1
  have h3_general : ∀ W : Finset ℕ, W ⊆ T1 → (∀ x ∈ W, 3 ∣ x + 1) →
      1 + (∑ r ∈ T0, v3c r) + W.card ≤ 2 * k := by
    intro W hWT1 hW3
    have hd0 : 3 ^ (∑ r ∈ T0, v3c r) ∣ ∏ r ∈ T0, (r + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun r _ => pow3_v3c_dvd r)
    have hd1 : 3 ^ W.card ∣ ∏ r ∈ T1, (r + 1) := by
      rw [← Finset.prod_const]
      exact (Finset.prod_dvd_prod_of_dvd _ _ hW3).trans
        (Finset.prod_dvd_prod_of_subset W T1 _ hWT1)
    have hprod01 : (∏ r ∈ T0, (r + 1)) * (∏ r ∈ T1, (r + 1)) = ∏ r ∈ T, (r + 1) :=
      Finset.prod_filter_mul_prod_filter_not T (· ≤ 127) (fun r => r + 1)
    have hd_all : 3 ^ (1 + (∑ r ∈ T0, v3c r) + W.card) ∣
        (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) := by
      rw [Nat.add_assoc, pow_add, pow_one, ← hprod01]
      exact mul_dvd_mul h3s (by rw [pow_add]; exact mul_dvd_mul hd0 hd1)
    rw [E] at hd_all
    have hc_prod : (3 ^ (1 + (∑ r ∈ T0, v3c r) + W.card)).Coprime (∏ r ∈ T, r) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      exact fun r hr => (Nat.coprime_primes Nat.prime_three (hT r hr).1).mpr
        (by have := (hT r hr).2.1; omega)
    have hc2 : (3 ^ (1 + (∑ r ∈ T0, v3c r) + W.card)).Coprime (2 ^ (p - 3 * k)) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    have hrd := hc2.dvd_of_dvd_mul_left (hc_prod.dvd_of_dvd_mul_right hd_all)
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul] at hrd
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hrd
  have hqT1 : q ∈ T1 := Finset.mem_filter.mpr ⟨hqT, by omega⟩
  have hS3_T1 : S3 ⊆ T1 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have h131 : ∀ l ∈ S3, Bfn l ≤ 66 / 65 := by
    intro l hl
    obtain ⟨hlL1, hl3⟩ := Finset.mem_filter.mp hl
    have hlT1 := (Finset.mem_filter.mp hlL1).1
    have hlP := (hT l (Finset.mem_filter.mp hlT1).1).1
    have hl127 := (Finset.mem_filter.mp hlT1).2
    have hge131 : 131 ≤ l := by
      by_contra! hlt
      have : l = 128 ∨ l = 129 ∨ l = 130 := by omega
      rcases this with rfl | rfl | rfl <;> exact absurd hlP (by norm_num)
    exact (B_anti (by decide : 2 ≤ 131) hge131).trans (by norm_num)
  have hS3_bound : (∑ r ∈ T0, v3c r) ≤ 2 * k - 2 ∧
      ∏ l ∈ S3, Bfn l ≤ (402 / 401) * ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r) := by
    by_cases hqS3 : q ∈ S3
    · have hb := h3_general S3 hS3_T1 (fun l hl => (Finset.mem_filter.mp hl).2)
      have hcard_pos : 1 ≤ S3.card := Finset.card_pos.mpr ⟨q, hqS3⟩
      have hc0_le : ∑ r ∈ T0, v3c r ≤ 2 * k - 2 := by omega
      have her_le : (S3.erase q).card ≤ (2 * k - 2) - ∑ r ∈ T0, v3c r := by
        have := Finset.card_erase_of_mem hqS3
        omega
      refine ⟨hc0_le, ?_⟩
      rw [← Finset.mul_prod_erase S3 Bfn hqS3]
      have hBq : Bfn q ≤ 402 / 401 := (B_anti (by decide : 2 ≤ 803) hq803).trans (by norm_num)
      have her_prod : ∏ l ∈ S3.erase q, Bfn l ≤ ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r) := by
        calc ∏ l ∈ S3.erase q, Bfn l
            ≤ ∏ _ ∈ S3.erase q, ((66 : ℚ) / 65) :=
              Finset.prod_le_prod (fun l hl => hBfn_nonneg_T1 l (hS3_T1 (Finset.mem_of_mem_erase hl)))
                (fun l hl => h131 l (Finset.mem_of_mem_erase hl))
          _ = ((66 : ℚ) / 65) ^ (S3.erase q).card := Finset.prod_const _
          _ ≤ ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r) :=
              pow_le_pow_right₀ (by norm_num) her_le
      exact mul_le_mul hBq her_prod
        (Finset.prod_nonneg fun l hl => hBfn_nonneg_T1 l (hS3_T1 (Finset.mem_of_mem_erase hl)))
        (by norm_num)
    · have hb := h3_general (insert q S3) (Finset.insert_subset hqT1 hS3_T1) (fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hxS3
        · omega
        · exact (Finset.mem_filter.mp hxS3).2)
      rw [Finset.card_insert_of_notMem hqS3] at hb
      have hc0_le : ∑ r ∈ T0, v3c r ≤ 2 * k - 2 := by omega
      have hS3_le : S3.card ≤ (2 * k - 2) - ∑ r ∈ T0, v3c r := by omega
      refine ⟨hc0_le, ?_⟩
      have h1 : ∏ l ∈ S3, Bfn l ≤ ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r) := by
        calc ∏ l ∈ S3, Bfn l
            ≤ ∏ _ ∈ S3, ((66 : ℚ) / 65) :=
              Finset.prod_le_prod (fun l hl => hBfn_nonneg_T1 l (hS3_T1 hl)) h131
          _ = ((66 : ℚ) / 65) ^ S3.card := Finset.prod_const _
          _ ≤ ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r) :=
              pow_le_pow_right₀ (by norm_num) hS3_le
      calc ∏ l ∈ S3, Bfn l
          ≤ 1 * ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r) := by linarith
        _ ≤ (402 / 401) * ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  -- Split Lrem into M1 (g l = 1) and Lc (g l != 1)
  set M1 := Lrem.filter (fun l => g l = 1)
  set Lc := Lrem.filter (fun l => ¬ g l = 1)
  have hM1_T1 : M1 ⊆ T1 :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hLc_T1 : Lc ⊆ T1 :=
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hmers : ∀ l ∈ M1, ∃ j, l + 1 = 2 ^ j := by
    intro l hl
    obtain ⟨hlr, hgl1⟩ := Finset.mem_filter.mp hl
    have hn3 := (Finset.mem_filter.mp hlr).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 := (hg l).2.1 hgl1 c hc hc2 hd
    exact hn3 ((Finset.mem_singleton.mp hc3) ▸ hd)
  have hM1_bound : ∏ l ∈ M1, Bfn l ≤ 2048 / 2047 := by
    have htb := tail_bound M1.card M1 8191 rfl (by decide) (fun l hl => by
      by_contra! hlt
      obtain ⟨j, hj⟩ := hmers l hl
      have hlT1 := hM1_T1 hl
      have hlP := (hT l (Finset.mem_filter.mp hlT1).1).1
      have hl127 := (Finset.mem_filter.mp hlT1).2
      have hsm := mersenne_small hlP hj hlt
      omega) (fun l hl l' hl' hlt => by
      obtain ⟨i, hi⟩ := hmers l hl
      obtain ⟨j, hj⟩ := hmers l' hl'
      have hij : i < j := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
        omega
      have step := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ j by omega)
      rw [pow_succ] at step
      omega)
    exact htb.trans (by norm_num)
  -- Bound Lc via injective map g : Lc -> T0_free
  set T0_free := T0.filter (fun c => ¬ ∃ s ∈ T0, c ∣ s + 1)
  have hg_maps : ∀ l ∈ Lc, g l ∈ T0_free := by
    intro l hl
    obtain ⟨hlr, hgl_ne1⟩ := Finset.mem_filter.mp hl
    obtain ⟨hlL1, _⟩ := Finset.mem_filter.mp hlr
    obtain ⟨hlT1, hgl_notT1⟩ := Finset.mem_filter.mp hlL1
    have hlT := (Finset.mem_filter.mp hlT1).1
    have hl127 := (Finset.mem_filter.mp hlT1).2
    have hc := (hg l).2.2.1 hgl_ne1
    have hc3 : g l ≠ 3 := by intro e; exact hc.2.2 (by simp [e])
    have hgT : g l ∈ T := hclosed (g l) hc.1 hc.2.1 hc3 l hlT (hg l).1
    have hg127 : g l ≤ 127 := by
      by_contra hgt
      exact hgl_notT1 (Finset.mem_filter.mpr ⟨hgT, hgt⟩)
    have hgT0 : g l ∈ T0 := Finset.mem_filter.mpr ⟨hgT, hg127⟩
    refine Finset.mem_filter.mpr ⟨hgT0, ?_⟩
    rintro ⟨s, hsT0, hgs⟩
    obtain ⟨hsT, hs127⟩ := Finset.mem_filter.mp hsT0
    have heq : l = s := huniq (g l) hc.1 hc.2.1 hc3 l hlT s hsT (hg l).1 hgs
    omega
  have hg_inj : Set.InjOn g Lc := by
    intro l1 h1 l2 h2 heq
    have hc := (hg l1).2.2.1 (Finset.mem_filter.mp h1).2
    have hc3 : g l1 ≠ 3 := by intro e; exact hc.2.2 (by simp [e])
    exact huniq (g l1) hc.1 hc.2.1 hc3
      l1 (Finset.mem_filter.mp (hLc_T1 h1)).1
      l2 (Finset.mem_filter.mp (hLc_T1 h2)).1
      (hg l1).1 (heq ▸ (hg l2).1)
  have hLc_bound : ∏ l ∈ Lc, Bfn l ≤
      ∏ r ∈ T0, (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r)) := by
    have hstep1 : ∏ l ∈ Lc, Bfn l ≤ ∏ l ∈ Lc, Bfn (mp (g l)) := by
      refine Finset.prod_le_prod (fun l hl => hBfn_nonneg_T1 l (hLc_T1 hl)) fun l hl => ?_
      have hgT0 := (Finset.mem_filter.mp (hg_maps l hl)).1
      have hlT1 := hLc_T1 hl
      have hlP := (hT l (Finset.mem_filter.mp hlT1).1).1
      have hn3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
      have hle := hmp_lb l hlT1 hlP hn3 (g l) hgT0 (hg l).1
      have h4 := hmp4 (g l) hgT0
      exact B_anti (by omega) hle
    have himg : ∏ l ∈ Lc, Bfn (mp (g l)) = ∏ c ∈ Lc.image g, Bfn (mp c) := by
      rw [Finset.prod_image (f := fun c => Bfn (mp c)) hg_inj]
    have hsub_img : Lc.image g ⊆ T0_free := by
      intro c hc
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      exact hg_maps l hl
    have hstep2 : ∏ c ∈ Lc.image g, Bfn (mp c) ≤ ∏ c ∈ T0_free, Bfn (mp c) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub_img
        (fun c hc => by linarith [Bfn_ge_one (hmp4 c (Finset.mem_filter.mp (hsub_img hc)).1)])
        (fun c hc _ => Bfn_ge_one (hmp4 c (Finset.mem_filter.mp hc).1))
    have hfilt_eq : ∏ c ∈ T0_free, Bfn (mp c) =
        ∏ r ∈ T0, (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r)) := by
      dsimp [T0_free]
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun r _ => ?_
      split_ifs <;> rfl
    exact hstep1.trans (himg.trans_le (hstep2.trans_eq hfilt_eq))
  -- Combine M1, Lc, S3 -> L1 -> T1 -> T
  have hLrem_split : (∏ l ∈ M1, Bfn l) * (∏ l ∈ Lc, Bfn l) = ∏ l ∈ Lrem, Bfn l :=
    Finset.prod_filter_mul_prod_filter_not Lrem (fun l => g l = 1) Bfn
  have hL1_split : (∏ l ∈ S3, Bfn l) * (∏ l ∈ Lrem, Bfn l) = ∏ l ∈ L1, Bfn l :=
    Finset.prod_filter_mul_prod_filter_not L1 (fun l => 3 ∣ l + 1) Bfn
  have hLrem_bound : ∏ l ∈ Lrem, Bfn l ≤
      (2048 / 2047) * ∏ r ∈ T0, (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r)) := by
    rw [← hLrem_split]
    exact mul_le_mul hM1_bound hLc_bound
      (Finset.prod_nonneg fun l hl => hBfn_nonneg_T1 l (hLc_T1 hl)) (by norm_num)
  have hL1_bound : ∏ l ∈ L1, Bfn l ≤
      ((402 / 401) * ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r)) *
        ((2048 / 2047) * ∏ r ∈ T0, (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r))) := by
    rw [← hL1_split]
    exact mul_le_mul hS3_bound.2 hLrem_bound
      (Finset.prod_nonneg fun l hl => hBfn_nonneg_T1 l ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _) hl))
      (by positivity)
  have hT_bound : ∏ r ∈ T, (((r : ℚ) + 1) / r) ≤
      (∏ r ∈ T0, (((r : ℚ) + 1) / r)) *
        (((402 / 401) * ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r)) *
          ((2048 / 2047) * ∏ r ∈ T0, (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r)))) := by
    rw [← hsplitT]
    exact mul_le_mul_of_nonneg_left (hpath1.trans hL1_bound)
      (Finset.prod_nonneg fun r _ => by positivity)
  -- Fold into effW using (66/65)^(2k-2 - sum) = (66/65)^(2k-2) * prod (65/66)^(v3c r)
  have hpow_id : ((66 : ℚ) / 65) ^ ((2 * k - 2) - ∑ r ∈ T0, v3c r) =
      ((66 : ℚ) / 65) ^ (2 * k - 2) * ∏ r ∈ T0, ((65 : ℚ) / 66) ^ (v3c r) := by
    rw [Finset.prod_pow_eq_pow_sum]
    have hinv : ((65 : ℚ) / 66) = ((66 : ℚ) / 65)⁻¹ := by norm_num
    rw [hinv, inv_pow, eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add,
        Nat.sub_add_cancel hS3_bound.1]
  have hprod_merge : (∏ r ∈ T0, (((r : ℚ) + 1) / r)) *
      (∏ r ∈ T0, (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r))) *
      (∏ r ∈ T0, ((65 : ℚ) / 66) ^ (v3c r)) =
      ∏ r ∈ T0, effW mp T0 r := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  refine hprod_lb.trans (hT_bound.trans_eq ?_)
  rw [hpow_id]
  calc (∏ r ∈ T0, (((r : ℚ) + 1) / r)) *
        (((402 / 401) * (((66 : ℚ) / 65) ^ (2 * k - 2) * ∏ r ∈ T0, ((65 : ℚ) / 66) ^ (v3c r))) *
          ((2048 / 2047) * ∏ r ∈ T0, (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r))))
      = (2048 / 2047) * (402 / 401) * ((66 : ℚ) / 65) ^ (2 * k - 2) *
          ((∏ r ∈ T0, (((r : ℚ) + 1) / r)) *
            (∏ r ∈ T0, (if ∃ s ∈ T0, r ∣ s + 1 then (1 : ℚ) else Bfn (mp r))) *
            (∏ r ∈ T0, ((65 : ℚ) / 66) ^ (v3c r))) := by ring
    _ = _ := by rw [hprod_merge]


private def mp_no5 : ℕ → ℕ
  | 11 => 241
  | 23 => 367
  | 31 => 991
  | 43 => 1117
  | 47 => 751
  | 53 => 211
  | 61 => 487
  | 71 => 283
  | 107 => 5563
  | 127 => 3301
  | _ => 4

private lemma check_mp_no5 :
    ∀ c ∈ ([11, 23, 31, 43, 47, 53, 61, 71, 107, 127] : List ℕ), ∀ j ∈ List.range (mp_no5 c / (2 * c) + 1),
      2 * c * j ≤ 128 ∨ (2 * c * j) % 3 = 0 ∨
      (([5, 7, 17, 67, 83, 331, 661] : List ℕ).any (fun f => (2 * c * j) % f == 0)) = true ∨
      compositeWitness (2 * c * j - 1) := by decide

private lemma mem_A_no5 {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (hclosed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ r ∈ T, c ∣ r + 1 → c ∈ T)
    (hforb_5 : 5 ∉ T) :
    ∀ r ∈ T.filter (· ≤ 127), r ∈ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ) := by
  have hn5 : 5 ∉ T := hforb_5
  have hn7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by decide)
  have hn17 : 17 ∉ T := fun h => (hT 17 h).2.2 (by decide)
  have hn67 : 67 ∉ T := fun h => (hT 67 h).2.2 (by decide)
  have hn83 : 83 ∉ T := fun h => (hT 83 h).2.2 (by decide)
  have hn331 : 331 ∉ T := fun h => (hT 331 h).2.2 (by decide)
  have hn661 : 661 ∉ T := fun h => (hT 661 h).2.2 (by decide)
  have hn13 : 13 ∉ T := fun h => hn7 (hclosed 7 (by norm_num) (by decide) (by decide) 13 h (by decide))
  have hn19 : 19 ∉ T := fun h => hn5 (hclosed 5 (by norm_num) (by decide) (by decide) 19 h (by decide))
  have hn29 : 29 ∉ T := fun h => hn5 (hclosed 5 (by norm_num) (by decide) (by decide) 29 h (by decide))
  have hn37 : 37 ∉ T := fun h => hn19 (hclosed 19 (by norm_num) (by decide) (by decide) 37 h (by decide))
  have hn41 : 41 ∉ T := fun h => hn7 (hclosed 7 (by norm_num) (by decide) (by decide) 41 h (by decide))
  have hn59 : 59 ∉ T := fun h => hn5 (hclosed 5 (by norm_num) (by decide) (by decide) 59 h (by decide))
  have hn73 : 73 ∉ T := fun h => hn37 (hclosed 37 (by norm_num) (by decide) (by decide) 73 h (by decide))
  have hn79 : 79 ∉ T := fun h => hn5 (hclosed 5 (by norm_num) (by decide) (by decide) 79 h (by decide))
  have hn89 : 89 ∉ T := fun h => hn5 (hclosed 5 (by norm_num) (by decide) (by decide) 89 h (by decide))
  have hn97 : 97 ∉ T := fun h => hn7 (hclosed 7 (by norm_num) (by decide) (by decide) 97 h (by decide))
  have hn101 : 101 ∉ T := fun h => hn17 (hclosed 17 (by norm_num) (by decide) (by decide) 101 h (by decide))
  have hn103 : 103 ∉ T := fun h => hn13 (hclosed 13 (by norm_num) (by decide) (by decide) 103 h (by decide))
  have hn109 : 109 ∉ T := fun h => hn5 (hclosed 5 (by norm_num) (by decide) (by decide) 109 h (by decide))
  have hn113 : 113 ∉ T := fun h => hn19 (hclosed 19 (by norm_num) (by decide) (by decide) 113 h (by decide))
  intro r hr
  obtain ⟨hrT, hr127⟩ := Finset.mem_filter.mp hr
  have hp := (hT r hrT).1
  have h3 := (hT r hrT).2.1
  interval_cases r
  · exfalso; norm_num at hp
  · exact absurd hrT hn5
  · exfalso; norm_num at hp
  · exact absurd hrT hn7
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exact absurd hrT hn13
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn17
  · exfalso; norm_num at hp
  · exact absurd hrT hn19
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn29
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn37
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn41
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn59
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn67
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exact absurd hrT hn73
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn79
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn83
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn89
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn97
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn101
  · exfalso; norm_num at hp
  · exact absurd hrT hn103
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exact absurd hrT hn109
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn113
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide

private lemma lb_mp_no5 {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (hclosed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ r ∈ T, c ∣ r + 1 → c ∈ T)
    (hforb_5 : 5 ∉ T) :
    (∀ c ∈ T.filter (· ≤ 127), 4 ≤ mp_no5 c) ∧
    (∀ l ∈ T.filter (fun r => ¬ r ≤ 127), l.Prime → ¬ 3 ∣ l + 1 →
      ∀ c ∈ T.filter (· ≤ 127), c ∣ l + 1 → mp_no5 c ≤ l) := by
  have hn5 : 5 ∉ T := hforb_5
  have hn7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by decide)
  have hn17 : 17 ∉ T := fun h => (hT 17 h).2.2 (by decide)
  have hn67 : 67 ∉ T := fun h => (hT 67 h).2.2 (by decide)
  have hn83 : 83 ∉ T := fun h => (hT 83 h).2.2 (by decide)
  have hn331 : 331 ∉ T := fun h => (hT 331 h).2.2 (by decide)
  have hn661 : 661 ∉ T := fun h => (hT 661 h).2.2 (by decide)
  have hmemA := mem_A_no5 hT hclosed hforb_5
  refine ⟨fun c hc => ?_, fun l hl hlP hn3 c hc hcl => ?_⟩
  · have hcA := hmemA c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcA
    rcases hcA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨hlT, hl127⟩ := Finset.mem_filter.mp hl
    have hcT := (Finset.mem_filter.mp hc).1
    have hcP := (hT c hcT).1
    have hc3 := (hT c hcT).2.1
    have hl_odd : l % 2 = 1 := Nat.odd_iff.mp (hlP.odd_of_ne_two (by omega))
    have h2dvd : 2 ∣ l + 1 := by omega
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hcP).mpr (by omega)
    obtain ⟨j, hj⟩ := hcop2c.mul_dvd_of_dvd_of_dvd h2dvd hcl
    have hcA := hmemA c hc
    have hcList : c ∈ ([11, 23, 31, 43, 47, 53, 61, 71, 107, 127] : List ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcA
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hcA
    by_contra! hlt
    have hj_le : j ≤ mp_no5 c / (2 * c) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * c)).mpr (by rw [Nat.mul_comm j (2 * c), ← hj]; omega)
    have hj_lt : j < mp_no5 c / (2 * c) + 1 := Nat.lt_succ_of_le hj_le
    rcases check_mp_no5 c hcList j (List.mem_range.mpr hj_lt) with h1 | h2 | h3 | h4
    · omega
    · exact hn3 (by omega)
    · rw [List.any_eq_true] at h3
      obtain ⟨f, hfL, hfm⟩ := h3
      rw [beq_iff_eq] at hfm
      have hfd : f ∣ l + 1 := by rw [hj]; exact Nat.dvd_of_mod_eq_zero hfm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfL
      rcases hfL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ‹_ ∉ T› (hclosed _ (by norm_num) (by decide) (by decide) l hlT hfd)
    · have heql : 2 * c * j - 1 = l := by omega
      exact not_prime_of_witness h4 (heql ▸ hlP)


private def mp_k4 : ℕ → ℕ
  | 5 => 199
  | 19 => 151
  | 23 => 229
  | 29 => 463
  | 31 => 619
  | 37 => 739
  | 47 => 751
  | 53 => 211
  | 59 => 2713
  | 61 => 487
  | 71 => 283
  | 73 => 1459
  | 79 => 157
  | 89 => 1423
  | 107 => 1069
  | 113 => 1129
  | 127 => 2539
  | _ => 4

private lemma check_mp_k4 :
    ∀ c ∈ ([5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127] : List ℕ), ∀ j ∈ List.range (mp_k4 c / (2 * c) + 1),
      2 * c * j ≤ 128 ∨ (2 * c * j) % 3 = 0 ∨
      (([7, 11, 17, 67, 83, 331, 661] : List ℕ).any (fun f => (2 * c * j) % f == 0)) = true ∨
      compositeWitness (2 * c * j - 1) := by decide

private lemma mem_A_k4 {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (hclosed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ r ∈ T, c ∣ r + 1 → c ∈ T)
    (hforb_11 : 11 ∉ T) :
    ∀ r ∈ T.filter (· ≤ 127), r ∈ ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ) := by
  have hn7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by decide)
  have hn11 : 11 ∉ T := hforb_11
  have hn17 : 17 ∉ T := fun h => (hT 17 h).2.2 (by decide)
  have hn67 : 67 ∉ T := fun h => (hT 67 h).2.2 (by decide)
  have hn83 : 83 ∉ T := fun h => (hT 83 h).2.2 (by decide)
  have hn331 : 331 ∉ T := fun h => (hT 331 h).2.2 (by decide)
  have hn661 : 661 ∉ T := fun h => (hT 661 h).2.2 (by decide)
  have hn13 : 13 ∉ T := fun h => hn7 (hclosed 7 (by norm_num) (by decide) (by decide) 13 h (by decide))
  have hn41 : 41 ∉ T := fun h => hn7 (hclosed 7 (by norm_num) (by decide) (by decide) 41 h (by decide))
  have hn43 : 43 ∉ T := fun h => hn11 (hclosed 11 (by norm_num) (by decide) (by decide) 43 h (by decide))
  have hn97 : 97 ∉ T := fun h => hn7 (hclosed 7 (by norm_num) (by decide) (by decide) 97 h (by decide))
  have hn101 : 101 ∉ T := fun h => hn17 (hclosed 17 (by norm_num) (by decide) (by decide) 101 h (by decide))
  have hn103 : 103 ∉ T := fun h => hn13 (hclosed 13 (by norm_num) (by decide) (by decide) 103 h (by decide))
  have hn109 : 109 ∉ T := fun h => hn11 (hclosed 11 (by norm_num) (by decide) (by decide) 109 h (by decide))
  intro r hr
  obtain ⟨hrT, hr127⟩ := Finset.mem_filter.mp hr
  have hp := (hT r hrT).1
  have h3 := (hT r hrT).2.1
  interval_cases r
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exact absurd hrT hn7
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn11
  · exfalso; norm_num at hp
  · exact absurd hrT hn13
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn17
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn41
  · exfalso; norm_num at hp
  · exact absurd hrT hn43
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn67
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn83
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn97
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact absurd hrT hn101
  · exfalso; norm_num at hp
  · exact absurd hrT hn103
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exact absurd hrT hn109
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · decide

private lemma lb_mp_k4 {T : Finset ℕ}
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (hclosed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ r ∈ T, c ∣ r + 1 → c ∈ T)
    (hforb_11 : 11 ∉ T) :
    (∀ c ∈ T.filter (· ≤ 127), 4 ≤ mp_k4 c) ∧
    (∀ l ∈ T.filter (fun r => ¬ r ≤ 127), l.Prime → ¬ 3 ∣ l + 1 →
      ∀ c ∈ T.filter (· ≤ 127), c ∣ l + 1 → mp_k4 c ≤ l) := by
  have hn7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by decide)
  have hn11 : 11 ∉ T := hforb_11
  have hn17 : 17 ∉ T := fun h => (hT 17 h).2.2 (by decide)
  have hn67 : 67 ∉ T := fun h => (hT 67 h).2.2 (by decide)
  have hn83 : 83 ∉ T := fun h => (hT 83 h).2.2 (by decide)
  have hn331 : 331 ∉ T := fun h => (hT 331 h).2.2 (by decide)
  have hn661 : 661 ∉ T := fun h => (hT 661 h).2.2 (by decide)
  have hmemA := mem_A_k4 hT hclosed hforb_11
  refine ⟨fun c hc => ?_, fun l hl hlP hn3 c hc hcl => ?_⟩
  · have hcA := hmemA c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcA
    rcases hcA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨hlT, hl127⟩ := Finset.mem_filter.mp hl
    have hcT := (Finset.mem_filter.mp hc).1
    have hcP := (hT c hcT).1
    have hc3 := (hT c hcT).2.1
    have hl_odd : l % 2 = 1 := Nat.odd_iff.mp (hlP.odd_of_ne_two (by omega))
    have h2dvd : 2 ∣ l + 1 := by omega
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hcP).mpr (by omega)
    obtain ⟨j, hj⟩ := hcop2c.mul_dvd_of_dvd_of_dvd h2dvd hcl
    have hcA := hmemA c hc
    have hcList : c ∈ ([5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127] : List ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcA
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hcA
    by_contra! hlt
    have hj_le : j ≤ mp_k4 c / (2 * c) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 2 * c)).mpr (by rw [Nat.mul_comm j (2 * c), ← hj]; omega)
    have hj_lt : j < mp_k4 c / (2 * c) + 1 := Nat.lt_succ_of_le hj_le
    rcases check_mp_k4 c hcList j (List.mem_range.mpr hj_lt) with h1 | h2 | h3 | h4
    · omega
    · exact hn3 (by omega)
    · rw [List.any_eq_true] at h3
      obtain ⟨f, hfL, hfm⟩ := h3
      rw [beq_iff_eq] at hfm
      have hfd : f ∣ l + 1 := by rw [hj]; exact Nat.dvd_of_mod_eq_zero hfm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfL
      rcases hfL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ‹_ ∉ T› (hclosed _ (by norm_num) (by decide) (by decide) l hlT hfd)
    · have heql : 2 * c * j - 1 = l := by omega
      exact not_prime_of_witness h4 (heql ▸ hlP)


set_option maxHeartbeats 800000 in
private theorem prove_five_mem {p : ℕ} (hp : p.Prime) (h400 : 400 < p) (hp3 : p % 3 = 2)
    {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * 4) * 9 ^ 4 * (∏ r ∈ T, r)) :
    5 ∈ T := by
  by_contra hn5
  have primes : ∀ q ∈ T, q.Prime ∧ q ≠ 2 := fun q h => ⟨(hT q h).1, by have := (hT q h).2.1; omega⟩
  have exc : ∀ c : ℕ, c.Prime → c ∣ 9 ^ 4 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul] at hd
    exact prime_dvd_prime_pow Nat.prime_three c hc hd
  have E' : (2 ^ p + 1) * 2 ^ (3 * 4 + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p + 1) * 9 ^ 4 * (∏ r ∈ T, r) := by
    calc _ = 2 ^ (3 * 4 + 1) * ((2 ^ p + 1) * (∏ r ∈ T, (r + 1))) := by ring
      _ = _ := by rw [E, ← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add]; congr 3; omega
  obtain ⟨S1, _, _, _, _, _, _, _⟩ := facts primes exc E'
  have hclosed0 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ r ∈ T, c ∣ r + 1 → c ∈ T :=
    fun c hc hc2 hc3 r hr hd => S1 c hc hc2 (by simp [hc3]) r hr hd
  obtain ⟨hmp4, hmp_lb⟩ := lb_mp_no5 hT hclosed0 hn5
  obtain ⟨_, _, hmain⟩ := backbone_bound hp h400 hp3 (by decide) (by decide) hT E mp_no5 hmp4 hmp_lb
  set T0 := T.filter (· ≤ 127)
  let U : Finset ℕ := {11, 23, 31, 43, 47, 53, 61, 71, 107, 127}
  have hprodU : ∏ r ∈ T0, effW mp_no5 T0 r ≤ ∏ r ∈ U, max 1 (effConst mp_no5 r) :=
    prod_subset_le_prod_max mp_no5 T0 T0 U (mem_A_no5 hT hclosed0 hn5) (fun r hr => by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hvalU : (2048 / 2047) * (402 / 401) * ((66 : ℚ) / 65) ^ (2 * 4 - 2) *
      (∏ r ∈ U, max 1 (effConst mp_no5 r)) < ((9 : ℚ) / 8) ^ 4 * (4096 / 4097) := by
    dsimp only [U]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [effConst, Bfn, mp_no5, v3c]
  have htot := hmain.trans (mul_le_mul_of_nonneg_left hprodU (by positivity))
  linarith

set_option maxHeartbeats 1200000 in
theorem solve : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R3.H1 := by
  intro p hp h400 hp3 T hT E
  have h5 : 5 ∈ T := prove_five_mem hp h400 hp3 hT E
  refine ⟨h5, ?_⟩
  by_contra hn11
  have primes : ∀ q ∈ T, q.Prime ∧ q ≠ 2 := fun q h => ⟨(hT q h).1, by have := (hT q h).2.1; omega⟩
  have exc : ∀ c : ℕ, c.Prime → c ∣ 9 ^ 4 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul] at hd
    exact prime_dvd_prime_pow Nat.prime_three c hc hd
  have E' : (2 ^ p + 1) * 2 ^ (3 * 4 + 1) * (∏ r ∈ T, (r + 1)) =
      2 ^ (p + 1) * 9 ^ 4 * (∏ r ∈ T, r) := by
    calc _ = 2 ^ (3 * 4 + 1) * ((2 ^ p + 1) * (∏ r ∈ T, (r + 1))) := by ring
      _ = _ := by rw [E, ← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add]; congr 3; omega
  obtain ⟨S1, _, _, _, _, _, _, _⟩ := facts primes exc E'
  have hclosed0 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ r ∈ T, c ∣ r + 1 → c ∈ T :=
    fun c hc hc2 hc3 r hr hd => S1 c hc hc2 (by simp [hc3]) r hr hd
  obtain ⟨hmp4, hmp_lb⟩ := lb_mp_k4 hT hclosed0 hn11
  obtain ⟨hclosed, huniq, hmain⟩ := backbone_bound hp h400 hp3 (by decide) (by decide) hT E mp_k4 hmp4 hmp_lb
  set T0 := T.filter (· ≤ 127)
  have hmemA := mem_A_k4 hT hclosed0 hn11
  have h5_0 : 5 ∈ T0 := Finset.mem_filter.mpr ⟨h5, by decide⟩
  let P1 : List ℕ := [5, 19, 29, 37, 59, 73, 79, 89, 113]
  let Urest : Finset ℕ := {23, 31, 47, 53, 61, 71, 107, 127}
  have hpart : (∏ r ∈ T0.filter (· ∈ P1), effW mp_k4 T0 r) *
      (∏ r ∈ T0.filter (· ∉ P1), effW mp_k4 T0 r) = ∏ r ∈ T0, effW mp_k4 T0 r :=
    Finset.prod_filter_mul_prod_filter_not T0 (· ∈ P1) (effW mp_k4 T0)
  have hrest_sub : T0.filter (· ∉ P1) ⊆ Urest := by
    intro r hr
    obtain ⟨hr0, hrnP1⟩ := Finset.mem_filter.mp hr
    have hrA := hmemA r hr0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrA
    rcases hrA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | exact absurd (by decide : _ ∈ P1) hrnP1
  have hprod_rest : ∏ r ∈ T0.filter (· ∉ P1), effW mp_k4 T0 r ≤
      ∏ r ∈ Urest, max 1 (effConst mp_k4 r) :=
    prod_subset_le_prod_max mp_k4 T0 (T0.filter (· ∉ P1)) Urest hrest_sub (fun r hr => by
      simp only [Urest, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have h5_uniq : ∀ x ∈ T0, ∀ y ∈ T0, 5 ∣ x + 1 → 5 ∣ y + 1 → x = y := fun x hx y hy dx dy =>
    huniq 5 (by norm_num) (by decide) (by decide) x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 dx dy
  have h19_uniq : ∀ x ∈ T0, ∀ y ∈ T0, 19 ∣ x + 1 → 19 ∣ y + 1 → x = y := fun x hx y hy dx dy =>
    huniq 19 (by norm_num) (by decide) (by decide) x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 dx dy
  -- Bound on P1 <= (6/5)*(65/66)*(20/19)*effConst 37*effConst 73 = 1.3178 (which beats all 7 cases!)
  have hpos5 : (0 : ℚ) ≤ (((5 : ℚ) + 1) / 5) * ((65 : ℚ) / 66) ^ v3c 5 := by simp [v3c]; positivity
  have hpos19 : (0 : ℚ) ≤ (((19 : ℚ) + 1) / 19) * ((65 : ℚ) / 66) ^ v3c 19 := by simp [v3c]; positivity
  let Ctop : ℚ := (6 / 5) * (65 / 66) * (20 / 19) * effConst mp_k4 37 * effConst mp_k4 73
  have hP1_bound : ∏ r ∈ T0.filter (· ∈ P1), effW mp_k4 T0 r ≤ Ctop := by
    by_cases h19 : 19 ∈ T0
    · have hn29 : 29 ∉ T0 := fun h => by have := h5_uniq 19 h19 29 h (by decide) (by decide); omega
      have hn59 : 59 ∉ T0 := fun h => by have := h5_uniq 19 h19 59 h (by decide) (by decide); omega
      have hn79 : 79 ∉ T0 := fun h => by have := h5_uniq 19 h19 79 h (by decide) (by decide); omega
      have hn89 : 89 ∉ T0 := fun h => by have := h5_uniq 19 h19 89 h (by decide) (by decide); omega
      by_cases h37 : 37 ∈ T0
      · have hn113 : 113 ∉ T0 := fun h => by have := h19_uniq 37 h37 113 h (by decide) (by decide); omega
        have hsub37 : ((T0.filter (· ∈ P1)).erase 5).erase 19 ⊆ ({37, 73} : Finset ℕ) := by
          intro r hr
          obtain ⟨hr19, hr'⟩ := Finset.mem_erase.mp hr
          obtain ⟨hr5, hr''⟩ := Finset.mem_erase.mp hr'
          obtain ⟨hr0, hrP1⟩ := Finset.mem_filter.mp hr''
          simp only [P1, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] at hrP1 ⊢
          rcases hrP1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hr5
          · exact absurd rfl hr19
          · exact absurd hr0 hn29
          · exact Or.inl rfl
          · exact absurd hr0 hn59
          · exact Or.inr rfl
          · exact absurd hr0 hn79
          · exact absurd hr0 hn89
          · exact absurd hr0 hn113
        have h5P1 : 5 ∈ T0.filter (· ∈ P1) := Finset.mem_filter.mpr ⟨h5_0, by decide⟩
        have h19e : 19 ∈ (T0.filter (· ∈ P1)).erase 5 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_filter.mpr ⟨h19, by decide⟩⟩
        rw [← Finset.mul_prod_erase (T0.filter (· ∈ P1)) _ h5P1,
            ← Finset.mul_prod_erase ((T0.filter (· ∈ P1)).erase 5) _ h19e,
            effW_hasPar mp_k4 T0 5 ⟨19, h19, by decide⟩,
            effW_hasPar mp_k4 T0 19 ⟨37, h37, by decide⟩]
        have htail : ∏ r ∈ ((T0.filter (· ∈ P1)).erase 5).erase 19, effW mp_k4 T0 r ≤
            effConst mp_k4 37 * effConst mp_k4 73 := by
          have h1 : ∏ r ∈ ((T0.filter (· ∈ P1)).erase 5).erase 19, effW mp_k4 T0 r ≤
              ∏ r ∈ ({37, 73} : Finset ℕ), max 1 (effConst mp_k4 r) := by
            refine (Finset.prod_le_prod (fun r hr => effW_nonneg mp_k4 T0 r (by
              have := hsub37 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> decide)) (fun r hr => (effW_le_const mp_k4 T0 r (by
              have := hsub37 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> decide)).trans (le_max_right 1 _))).trans ?_
            exact Finset.prod_le_prod_of_subset_of_one_le hsub37
              (fun _ _ => by positivity) (fun _ _ _ => le_max_left 1 _)
          refine h1.trans ?_
          rw [Finset.prod_pair (by decide)]
          norm_num [effConst, Bfn, mp_k4, v3c]
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hpos19) hpos5
        refine hmul.trans ?_
        norm_num [Ctop, effConst, Bfn, mp_k4, v3c]
      · have hn73 : 73 ∉ T0 := fun h73 => h37 (Finset.mem_filter.mpr
          ⟨hclosed 37 (by norm_num) (by decide) (by decide) 73 (Finset.mem_filter.mp h73).1 (by decide), by decide⟩)
        have hsub113 : (T0.filter (· ∈ P1)).erase 5 ⊆ ({19, 113} : Finset ℕ) := by
          intro r hr
          obtain ⟨hr5, hr'⟩ := Finset.mem_erase.mp hr
          obtain ⟨hr0, hrP1⟩ := Finset.mem_filter.mp hr'
          simp only [P1, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] at hrP1 ⊢
          rcases hrP1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hr5
          · exact Or.inl rfl
          · exact absurd hr0 hn29
          · exact absurd hr0 h37
          · exact absurd hr0 hn59
          · exact absurd hr0 hn73
          · exact absurd hr0 hn79
          · exact absurd hr0 hn89
          · exact Or.inr rfl
        have h5P1 : 5 ∈ T0.filter (· ∈ P1) := Finset.mem_filter.mpr ⟨h5_0, by decide⟩
        rw [← Finset.mul_prod_erase (T0.filter (· ∈ P1)) _ h5P1,
            effW_hasPar mp_k4 T0 5 ⟨19, h19, by decide⟩]
        have htail : ∏ r ∈ (T0.filter (· ∈ P1)).erase 5, effW mp_k4 T0 r ≤
            ∏ r ∈ ({19, 113} : Finset ℕ), max 1 (effConst mp_k4 r) := by
          refine (Finset.prod_le_prod (fun r hr => effW_nonneg mp_k4 T0 r (by
            have := hsub113 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> decide)) (fun r hr => (effW_le_const mp_k4 T0 r (by
            have := hsub113 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> decide)).trans (le_max_right 1 _))).trans ?_
          exact Finset.prod_le_prod_of_subset_of_one_le hsub113
            (fun _ _ => by positivity) (fun _ _ _ => le_max_left 1 _)
        refine (mul_le_mul_of_nonneg_left htail hpos5).trans ?_
        rw [Finset.prod_pair (by decide)]
        norm_num [Ctop, effConst, Bfn, mp_k4, v3c]
    · -- 19 not in T0 => 37, 113, 73 not in T0!
      have hn37 : 37 ∉ T0 := fun h37 => h19 (Finset.mem_filter.mpr
        ⟨hclosed 19 (by norm_num) (by decide) (by decide) 37 (Finset.mem_filter.mp h37).1 (by decide), by decide⟩)
      have hn113 : 113 ∉ T0 := fun h113 => h19 (Finset.mem_filter.mpr
        ⟨hclosed 19 (by norm_num) (by decide) (by decide) 113 (Finset.mem_filter.mp h113).1 (by decide), by decide⟩)
      have hn73 : 73 ∉ T0 := fun h73 => hn37 (Finset.mem_filter.mpr
        ⟨hclosed 37 (by norm_num) (by decide) (by decide) 73 (Finset.mem_filter.mp h73).1 (by decide), by decide⟩)
      have hP1_eq : T0.filter (· ∈ P1) = T0.filter (· ∈ ([5, 29, 59, 79, 89] : List ℕ)) := by
        ext r; simp only [Finset.mem_filter, P1, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨hr0, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
          · exact ⟨hr0, Or.inl rfl⟩
          · exact absurd hr0 h19
          · exact ⟨hr0, Or.inr (Or.inl rfl)⟩
          · exact absurd hr0 hn37
          · exact ⟨hr0, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact absurd hr0 hn73
          · exact ⟨hr0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · exact ⟨hr0, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
          · exact absurd hr0 hn113
        · rintro ⟨hr0, rfl | rfl | rfl | rfl | rfl⟩
          · exact ⟨hr0, Or.inl rfl⟩
          · exact ⟨hr0, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨hr0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
          · exact ⟨hr0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
          · exact ⟨hr0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
      rw [hP1_eq]
      by_cases h29 : 29 ∈ T0
      · have hset : T0.filter (· ∈ ([5, 29, 59, 79, 89] : List ℕ)) = {5, 29} := by
          ext r; simp only [Finset.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hr0, rfl | rfl | rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exfalso; have := h5_uniq 29 h29 59 hr0 (by decide) (by decide); omega
            · exfalso; have := h5_uniq 29 h29 79 hr0 (by decide) (by decide); omega
            · exfalso; have := h5_uniq 29 h29 89 hr0 (by decide) (by decide); omega
          · rintro (rfl | rfl)
            · exact ⟨h5_0, Or.inl rfl⟩
            · exact ⟨h29, Or.inr (Or.inl rfl)⟩
        rw [hset, Finset.prod_pair (by decide), effW_hasPar mp_k4 T0 5 ⟨29, h29, by decide⟩]
        refine (mul_le_mul_of_nonneg_left (effW_le_const mp_k4 T0 29 (by decide)) hpos5).trans ?_
        norm_num [Ctop, effConst, Bfn, mp_k4, v3c]
      · by_cases h59 : 59 ∈ T0
        · have hset : T0.filter (· ∈ ([5, 29, 59, 79, 89] : List ℕ)) = {5, 59} := by
            ext r; simp only [Finset.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hr0, rfl | rfl | rfl | rfl | rfl⟩
              · exact Or.inl rfl
              · exact absurd hr0 h29
              · exact Or.inr rfl
              · exfalso; have := h5_uniq 59 h59 79 hr0 (by decide) (by decide); omega
              · exfalso; have := h5_uniq 59 h59 89 hr0 (by decide) (by decide); omega
            · rintro (rfl | rfl)
              · exact ⟨h5_0, Or.inl rfl⟩
              · exact ⟨h59, Or.inr (Or.inr (Or.inl rfl))⟩
          rw [hset, Finset.prod_pair (by decide), effW_hasPar mp_k4 T0 5 ⟨59, h59, by decide⟩]
          refine (mul_le_mul_of_nonneg_left (effW_le_const mp_k4 T0 59 (by decide)) hpos5).trans ?_
          norm_num [Ctop, effConst, Bfn, mp_k4, v3c]
        · by_cases h79 : 79 ∈ T0
          · have hset : T0.filter (· ∈ ([5, 29, 59, 79, 89] : List ℕ)) = {5, 79} := by
              ext r; simp only [Finset.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hr0, rfl | rfl | rfl | rfl | rfl⟩
                · exact Or.inl rfl
                · exact absurd hr0 h29
                · exact absurd hr0 h59
                · exact Or.inr rfl
                · exfalso; have := h5_uniq 79 h79 89 hr0 (by decide) (by decide); omega
              · rintro (rfl | rfl)
                · exact ⟨h5_0, Or.inl rfl⟩
                · exact ⟨h79, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
            rw [hset, Finset.prod_pair (by decide), effW_hasPar mp_k4 T0 5 ⟨79, h79, by decide⟩]
            refine (mul_le_mul_of_nonneg_left (effW_le_const mp_k4 T0 79 (by decide)) hpos5).trans ?_
            norm_num [Ctop, effConst, Bfn, mp_k4, v3c]
          · by_cases h89 : 89 ∈ T0
            · have hset : T0.filter (· ∈ ([5, 29, 59, 79, 89] : List ℕ)) = {5, 89} := by
                ext r; simp only [Finset.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hr0, rfl | rfl | rfl | rfl | rfl⟩
                  · exact Or.inl rfl
                  · exact absurd hr0 h29
                  · exact absurd hr0 h59
                  · exact absurd hr0 h79
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨h5_0, Or.inl rfl⟩
                  · exact ⟨h89, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
              rw [hset, Finset.prod_pair (by decide), effW_hasPar mp_k4 T0 5 ⟨89, h89, by decide⟩]
              refine (mul_le_mul_of_nonneg_left (effW_le_const mp_k4 T0 89 (by decide)) hpos5).trans ?_
              norm_num [Ctop, effConst, Bfn, mp_k4, v3c]
            · have hset : T0.filter (· ∈ ([5, 29, 59, 79, 89] : List ℕ)) = {5} := by
                ext r; simp only [Finset.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hr0, rfl | rfl | rfl | rfl | rfl⟩
                  · rfl
                  · exact absurd hr0 h29
                  · exact absurd hr0 h59
                  · exact absurd hr0 h79
                  · exact absurd hr0 h89
                · rintro rfl
                  exact ⟨h5_0, Or.inl rfl⟩
              rw [hset, Finset.prod_singleton]
              exact (effW_le_const mp_k4 T0 5 (by decide)).trans (by norm_num [Ctop, effConst, Bfn, mp_k4, v3c])
  have hcomb : ∏ r ∈ T0, effW mp_k4 T0 r ≤ Ctop * (∏ r ∈ Urest, max 1 (effConst mp_k4 r)) := by
    rw [← hpart]
    exact mul_le_mul hP1_bound hprod_rest
      (Finset.prod_nonneg fun r hr => effW_nonneg mp_k4 T0 r (hmp4 r (Finset.mem_filter.mp hr).1))
      (by norm_num [Ctop, effConst, Bfn, mp_k4, v3c])
  have hnum : (2048 / 2047) * (402 / 401) * ((66 : ℚ) / 65) ^ (2 * 4 - 2) *
      (Ctop * (∏ r ∈ Urest, max 1 (effConst mp_k4 r))) <
      ((9 : ℚ) / 8) ^ 4 * (4096 / 4097) := by
    dsimp only [Ctop, Urest]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [effConst, Bfn, mp_k4, v3c]
  have htot := hmain.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
  linarith

end W22F78430

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R3.H1 := W22F78430.solve
