import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R3.H3 := by
  intro a p r ha hp hr hne hdvd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hodd : ¬ 2 ∣ 2 ^ (k + 1) + 1 := by
    have : 2 ^ (k + 1) + 1 = 2 * 2 ^ k + 1 := by rw [pow_succ]; ring
    omega
  have hp2 : p ≠ 2 := by rintro rfl; exact hodd ((dvd_mul_right 2 r).trans hdvd)
  have hr2 : r ≠ 2 := by rintro rfl; exact hodd ((dvd_mul_left 2 p).trans hdvd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hpr_le : p * r ≤ 2 ^ (k + 1) + 1 := Nat.le_of_dvd (by positivity) hdvd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, sq]
    exact (Nat.mul_lt_mul_of_pos_left hlt (by omega)).trans_le hpr_le
  · rw [min_eq_right hgt.le, sq]
    exact (Nat.mul_lt_mul_of_pos_right hgt (by omega)).trans_le hpr_le
