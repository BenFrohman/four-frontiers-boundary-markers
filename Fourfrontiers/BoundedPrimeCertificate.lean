/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Fourfrontiers.BoundedPrimeCertificate

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace P2Q

/-- The cubic polynomial f(p) = p³ - p² - 12 arising from the p²q reduction. -/
def fCubic (p : ℕ) : ℕ := p ^ 3 - p ^ 2 - 12

/-- `n` is of the form `r² * s` for distinct primes `r` and `s`. -/
def IsDistinctPrimeSquare (n : ℕ) : Prop :=
  ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r ≠ s ∧ r ^ 2 * s = n

/-- `P2 p` means `fCubic p` is not of the form `r² * s` for distinct primes `r, s`. -/
def P2 (p : ℕ) : Prop := ¬ IsDistinctPrimeSquare (fCubic p)

/-- Concrete predicate `P₃ p`. -/
def P3 (p : ℕ) : Prop :=
  p % 4 = 3 → P2 p

lemma not_dps_zero : ¬ IsDistinctPrimeSquare 0 := by
  rintro ⟨r, s, hr, hs, -, hprod⟩
  rcases Nat.mul_eq_zero.mp hprod with h | h
  · exact hr.ne_zero (Nat.pow_eq_zero.mp h).1
  · exact hs.ne_zero h

lemma two_dvd_of_odd_mod {a b : ℕ} (ha : a % 2 = 1) (h : 2 ∣ a * b) : 2 ∣ b :=
  (Nat.Prime.dvd_mul Nat.prime_two |>.mp h).resolve_left (fun ha2 => by
    have : a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp ha2
    omega)

lemma odd_pow_two_mod_two {r : ℕ} (h : r % 2 = 1) : r ^ 2 % 2 = 1 := by
  calc r ^ 2 % 2 = (r % 2) ^ 2 % 2 := Nat.pow_mod r 2 2
    _ = 1 ^ 2 % 2 := by rw [h]
    _ = 1 := rfl

lemma odd_of_eq_two_mul_add_one {r k : ℕ} (hk : r = 2 * k + 1) : r % 2 = 1 := by
  rw [hk, Nat.mul_add_mod_self_left]

lemma odd_sq_mul_two_mod_four {r k : ℕ} (hk : r = 2 * k + 1) :
    (r ^ 2 * 2) % 4 = 2 := by
  have hex : r ^ 2 = 4 * (k * (k + 1)) + 1 := by
    rw [hk]; ring
  have hmul : r ^ 2 * 2 = 4 * (2 * (k * (k + 1))) + 2 := by
    rw [hex]; ring
  rw [hmul, Nat.mul_add_mod_self_left]

/-- If `8 ∣ n`, then `n` is not of the form `r² * s` for distinct primes `r, s`. -/
lemma not_dps_eight {n : ℕ} (h8 : 8 ∣ n) : ¬ IsDistinctPrimeSquare n := by
  rintro ⟨r, s, hr, hs, hne, hprod⟩
  have h8' : 8 ∣ r ^ 2 * s := hprod ▸ h8
  rcases hr.eq_two_or_odd' with rfl | hodd
  · have : 8 ∣ 4 * s := by simpa [pow_two] using h8'
    have h2s : 2 ∣ s := by
      rcases this with ⟨t, ht⟩
      have : s = 2 * t := by
        have h' : 4 * (2 * t) = 4 * s := by
          calc 4 * (2 * t) = 8 * t := by ring
            _ = 4 * s := ht.symm
        exact (Nat.mul_left_cancel (by decide : 0 < 4) h').symm
      exact ⟨t, this⟩
    have hs2 : s = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp h2s |>.symm
    exact hne hs2.symm
  · rcases hodd with ⟨k, hk⟩
    have h2s : 2 ∣ s := by
      have h2n : 2 ∣ r ^ 2 * s := dvd_trans (by decide : 2 ∣ 8) h8'
      have hr2odd : r ^ 2 % 2 = 1 :=
        odd_pow_two_mod_two (odd_of_eq_two_mul_add_one hk)
      exact two_dvd_of_odd_mod hr2odd h2n
    have hs2 : s = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp h2s |>.symm
    subst hs2
    have hnot : ¬ 4 ∣ r ^ 2 * 2 := by
      intro h4
      have hmod0 : (r ^ 2 * 2) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4
      have hmod2 : (r ^ 2 * 2) % 4 = 2 := odd_sq_mul_two_mod_four hk
      omega
    exact hnot (dvd_trans (by decide : 4 ∣ 8) h8')

lemma not_self_sqrt {k t : ℕ} (hlo : t ^ 2 < k) (hhi : k < (t + 1) ^ 2) :
    Nat.sqrt k ^ 2 ≠ k := by
  have : Nat.sqrt k = t := ((Nat.eq_sqrt').2 ⟨Nat.le_of_lt hlo, hhi⟩).symm
  rw [this]
  exact ne_of_lt hlo

lemma not_sq_mul_two {n k : ℕ} (hk : n = 2 * k) (hs : Nat.sqrt k ^ 2 ≠ k) :
    ∀ r, ¬ (Nat.Prime r ∧ r ^ 2 * 2 = n) := by
  rintro r ⟨-, hprod⟩
  have : r ^ 2 = k := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    calc 2 * r ^ 2
        = r ^ 2 * 2 := Nat.mul_comm _ _
      _ = n := hprod
      _ = 2 * k := hk
  exact hs (by rw [← this, Nat.sqrt_eq'])

/-- If `v₂(n) = 1` and `n / 2` is not a square, then `n` is not `r² * s` for distinct primes. -/
lemma not_dps_v2_one {n : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n)
    (hnot : ∀ r, ¬ (Nat.Prime r ∧ r ^ 2 * 2 = n)) :
    ¬ IsDistinctPrimeSquare n := by
  rintro ⟨r, s, hr, hs, -, hprod⟩
  rcases hr.eq_two_or_odd' with rfl | hodd
  · exact h4 (by
      rw [← hprod, pow_two]
      exact dvd_mul_right 4 s)
  · have h2s : 2 ∣ s := by
      have h2n : 2 ∣ r ^ 2 * s := by
        rw [hprod]; exact h2
      rcases hodd with ⟨k, hk⟩
      have hr2odd : r ^ 2 % 2 = 1 :=
        odd_pow_two_mod_two (odd_of_eq_two_mul_add_one hk)
      exact two_dvd_of_odd_mod hr2odd h2n
    have hs2 : s = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp h2s |>.symm
    exact hnot r ⟨hr, hs2 ▸ hprod⟩

/-- If `n = 4 * m` with `m` odd and composite, then `n` is not `r² * s` for distinct primes. -/
lemma not_dps_v2_two {m : ℕ} (hodd : m % 2 = 1) (hnp : ¬ Nat.Prime m) :
    ¬ IsDistinctPrimeSquare (4 * m) := by
  rintro ⟨r, s, hr, hs, -, hprod⟩
  rcases hr.eq_two_or_odd' with rfl | hodd_r
  · have : s = m := by
      have h' : 4 * s = 4 * m := by
        simpa [pow_two] using hprod
      exact Nat.mul_left_cancel (by decide : 0 < 4) h'
    exact hnp (this ▸ hs)
  · rcases hodd_r with ⟨k, hk⟩
    have h4s : 4 ∣ s := by
      have h4n : 4 ∣ r ^ 2 * s := by
        rw [hprod]
        exact dvd_mul_right 4 m
      have hr2 : r ^ 2 = 4 * (k * (k + 1)) + 1 := by
        rw [hk]; ring
      have hsplit : r ^ 2 * s = 4 * (k * (k + 1) * s) + s := by
        rw [hr2]; ring
      have : 4 ∣ 4 * (k * (k + 1) * s) + s := by
        rw [← hsplit]; exact h4n
      exact (Nat.dvd_add_iff_right (dvd_mul_right 4 (k * (k + 1) * s))).mpr this
    have h2s : 2 ∣ s := dvd_trans (by decide : 2 ∣ 4) h4s
    have hs2 : s = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp h2s |>.symm
    subst hs2
    exact (by decide : ¬ 4 ∣ (2 : ℕ)) h4s

lemma p3_of_p2 {p : ℕ} (h : P2 p) : P3 p := fun _ => h

lemma p3_of_not_mod {p : ℕ} (h : p % 4 ≠ 3) : P3 p := fun hm => (h hm).elim

lemma iff_p2_of_not_exception {p : ℕ}
    (hne : ¬ (p = 17 ∨ p = 89)) (hP : P2 p) :
    (p = 17 ∨ p = 89) ↔ ¬ P2 p :=
  ⟨fun h => (hne h).elim, fun h => (h hP).elim⟩

lemma iff_not_p2_exception {p : ℕ}
    (heq : p = 17 ∨ p = 89) (hP : ¬ P2 p) :
    (p = 17 ∨ p = 89) ↔ ¬ P2 p :=
  ⟨fun _ => hP, fun _ => heq⟩

lemma prime_1153 : Nat.Prime 1153 := by norm_num

lemma prime_174259 : Nat.Prime 174259 := by norm_num

lemma not_p2_17 : ¬ P2 17 := by
  intro h
  apply h
  refine ⟨2, 1153, Nat.prime_two, prime_1153, ?_, ?_⟩
  · decide
  · norm_num [fCubic]

lemma not_p2_89 : ¬ P2 89 := by
  intro h
  apply h
  refine ⟨2, 174259, Nat.prime_two, prime_174259, ?_, ?_⟩
  · decide
  · norm_num [fCubic]

lemma primes_lt_100 {p : ℕ} (hpB : p < 100) (hp : Nat.Prime p) :
    p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
      61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by
  interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) hp).elim

lemma p2_2 : P2 2 := by
  have hn : fCubic 2 = 0 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_zero h

lemma p2_5 : P2 5 :=
  fun h => not_dps_eight (by norm_num [fCubic] : 8 ∣ fCubic 5) h

lemma p2_13 : P2 13 :=
  fun h => not_dps_eight (by norm_num [fCubic] : 8 ∣ fCubic 13) h

lemma p2_29 : P2 29 :=
  fun h => not_dps_eight (by norm_num [fCubic] : 8 ∣ fCubic 29) h

lemma p2_37 : P2 37 :=
  fun h => not_dps_eight (by norm_num [fCubic] : 8 ∣ fCubic 37) h

lemma p2_53 : P2 53 :=
  fun h => not_dps_eight (by norm_num [fCubic] : 8 ∣ fCubic 53) h

lemma p2_61 : P2 61 :=
  fun h => not_dps_eight (by norm_num [fCubic] : 8 ∣ fCubic 61) h

lemma p2_3 : P2 3 := by
  have hn : fCubic 3 = 6 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 6) (by decide : ¬ 4 ∣ 6)
    (not_sq_mul_two (n := 6) (k := 3) rfl
      (not_self_sqrt (t := 1) (by decide) (by decide))) h

lemma p2_7 : P2 7 := by
  have hn : fCubic 7 = 282 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 282) (by decide : ¬ 4 ∣ 282)
    (not_sq_mul_two (n := 282) (k := 141) rfl
      (not_self_sqrt (t := 11) (by decide) (by decide))) h

lemma p2_11 : P2 11 := by
  have hn : fCubic 11 = 1198 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 1198) (by decide : ¬ 4 ∣ 1198)
    (not_sq_mul_two (n := 1198) (k := 599) rfl
      (not_self_sqrt (t := 24) (by decide) (by decide))) h

lemma p2_19 : P2 19 := by
  have hn : fCubic 19 = 6486 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 6486) (by decide : ¬ 4 ∣ 6486)
    (not_sq_mul_two (n := 6486) (k := 3243) rfl
      (not_self_sqrt (t := 56) (by decide) (by decide))) h

lemma p2_23 : P2 23 := by
  have hn : fCubic 23 = 11626 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 11626) (by decide : ¬ 4 ∣ 11626)
    (not_sq_mul_two (n := 11626) (k := 5813) rfl
      (not_self_sqrt (t := 76) (by decide) (by decide))) h

lemma p2_31 : P2 31 := by
  have hn : fCubic 31 = 28818 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 28818) (by decide : ¬ 4 ∣ 28818)
    (not_sq_mul_two (n := 28818) (k := 14409) rfl
      (not_self_sqrt (t := 120) (by decide) (by decide))) h

lemma p2_43 : P2 43 := by
  have hn : fCubic 43 = 77646 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 77646) (by decide : ¬ 4 ∣ 77646)
    (not_sq_mul_two (n := 77646) (k := 38823) rfl
      (not_self_sqrt (t := 197) (by decide) (by decide))) h

lemma p2_47 : P2 47 := by
  have hn : fCubic 47 = 101602 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 101602) (by decide : ¬ 4 ∣ 101602)
    (not_sq_mul_two (n := 101602) (k := 50801) rfl
      (not_self_sqrt (t := 225) (by decide) (by decide))) h

lemma p2_59 : P2 59 := by
  have hn : fCubic 59 = 201886 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 201886) (by decide : ¬ 4 ∣ 201886)
    (not_sq_mul_two (n := 201886) (k := 100943) rfl
      (not_self_sqrt (t := 317) (by decide) (by decide))) h

lemma p2_67 : P2 67 := by
  have hn : fCubic 67 = 296262 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 296262) (by decide : ¬ 4 ∣ 296262)
    (not_sq_mul_two (n := 296262) (k := 148131) rfl
      (not_self_sqrt (t := 384) (by decide) (by decide))) h

lemma p2_71 : P2 71 := by
  have hn : fCubic 71 = 352858 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 352858) (by decide : ¬ 4 ∣ 352858)
    (not_sq_mul_two (n := 352858) (k := 176429) rfl
      (not_self_sqrt (t := 420) (by decide) (by decide))) h

lemma p2_79 : P2 79 := by
  have hn : fCubic 79 = 486786 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 486786) (by decide : ¬ 4 ∣ 486786)
    (not_sq_mul_two (n := 486786) (k := 243393) rfl
      (not_self_sqrt (t := 493) (by decide) (by decide))) h

lemma p2_83 : P2 83 := by
  have hn : fCubic 83 = 564886 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_one (by decide : 2 ∣ 564886) (by decide : ¬ 4 ∣ 564886)
    (not_sq_mul_two (n := 564886) (k := 282443) rfl
      (not_self_sqrt (t := 531) (by decide) (by decide))) h

lemma not_prime_16807 : ¬ Nat.Prime 16807 := by
  have hmul : 16807 = 7 * 2401 := by decide
  rw [hmul]
  exact Nat.not_prime_mul (by decide : 7 ≠ 1) (by decide : 2401 ≠ 1)

lemma p2_41 : P2 41 := by
  have hn : fCubic 41 = 4 * 16807 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_two (by decide : 16807 % 2 = 1) not_prime_16807 h

lemma not_prime_95919 : ¬ Nat.Prime 95919 := by
  have hmul : 95919 = 3 * 31973 := by decide
  rw [hmul]
  exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 31973 ≠ 1)

lemma p2_73 : P2 73 := by
  have hn : fCubic 73 = 4 * 95919 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_two (by decide : 95919 % 2 = 1) not_prime_95919 h

lemma not_prime_225813 : ¬ Nat.Prime 225813 := by
  have hmul : 225813 = 3 * 75271 := by decide
  rw [hmul]
  exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 75271 ≠ 1)

lemma p2_97 : P2 97 := by
  have hn : fCubic 97 = 4 * 225813 := by norm_num [fCubic]
  intro h
  rw [hn] at h
  exact not_dps_v2_two (by decide : 225813 % 2 = 1) not_prime_225813 h

/-- Among primes `p < 100`, `P2` fails exactly at `p = 17` and `p = 89` and holds
    at every other such prime; `P3` holds at every prime `p < 100`. -/
theorem cert_below_100 :
    (∀ p < 100, Nat.Prime p → ((p = 17 ∨ p = 89) ↔ ¬ P2 p) ∧ P3 p) ∧
      Nat.Prime 17 ∧ Nat.Prime 89 := by
  refine ⟨?_, by decide, by decide⟩
  intro p hpB hpPrime
  have hmem := primes_lt_100 hpB hpPrime
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- p = 2
    exact ⟨iff_p2_of_not_exception (by decide) p2_2, p3_of_not_mod (by decide : ¬ 2 % 4 = 3)⟩
  · -- p = 3
    exact ⟨iff_p2_of_not_exception (by decide) p2_3, p3_of_p2 p2_3⟩
  · -- p = 5
    exact ⟨iff_p2_of_not_exception (by decide) p2_5, p3_of_not_mod (by decide : ¬ 5 % 4 = 3)⟩
  · -- p = 7
    exact ⟨iff_p2_of_not_exception (by decide) p2_7, p3_of_p2 p2_7⟩
  · -- p = 11
    exact ⟨iff_p2_of_not_exception (by decide) p2_11, p3_of_p2 p2_11⟩
  · -- p = 13
    exact ⟨iff_p2_of_not_exception (by decide) p2_13, p3_of_not_mod (by decide : ¬ 13 % 4 = 3)⟩
  · -- p = 17
    exact ⟨iff_not_p2_exception (by decide) not_p2_17,
      p3_of_not_mod (by decide : ¬ 17 % 4 = 3)⟩
  · -- p = 19
    exact ⟨iff_p2_of_not_exception (by decide) p2_19, p3_of_p2 p2_19⟩
  · -- p = 23
    exact ⟨iff_p2_of_not_exception (by decide) p2_23, p3_of_p2 p2_23⟩
  · -- p = 29
    exact ⟨iff_p2_of_not_exception (by decide) p2_29, p3_of_not_mod (by decide : ¬ 29 % 4 = 3)⟩
  · -- p = 31
    exact ⟨iff_p2_of_not_exception (by decide) p2_31, p3_of_p2 p2_31⟩
  · -- p = 37
    exact ⟨iff_p2_of_not_exception (by decide) p2_37, p3_of_not_mod (by decide : ¬ 37 % 4 = 3)⟩
  · -- p = 41
    exact ⟨iff_p2_of_not_exception (by decide) p2_41, p3_of_not_mod (by decide : ¬ 41 % 4 = 3)⟩
  · -- p = 43
    exact ⟨iff_p2_of_not_exception (by decide) p2_43, p3_of_p2 p2_43⟩
  · -- p = 47
    exact ⟨iff_p2_of_not_exception (by decide) p2_47, p3_of_p2 p2_47⟩
  · -- p = 53
    exact ⟨iff_p2_of_not_exception (by decide) p2_53, p3_of_not_mod (by decide : ¬ 53 % 4 = 3)⟩
  · -- p = 59
    exact ⟨iff_p2_of_not_exception (by decide) p2_59, p3_of_p2 p2_59⟩
  · -- p = 61
    exact ⟨iff_p2_of_not_exception (by decide) p2_61, p3_of_not_mod (by decide : ¬ 61 % 4 = 3)⟩
  · -- p = 67
    exact ⟨iff_p2_of_not_exception (by decide) p2_67, p3_of_p2 p2_67⟩
  · -- p = 71
    exact ⟨iff_p2_of_not_exception (by decide) p2_71, p3_of_p2 p2_71⟩
  · -- p = 73
    exact ⟨iff_p2_of_not_exception (by decide) p2_73, p3_of_not_mod (by decide : ¬ 73 % 4 = 3)⟩
  · -- p = 79
    exact ⟨iff_p2_of_not_exception (by decide) p2_79, p3_of_p2 p2_79⟩
  · -- p = 83
    exact ⟨iff_p2_of_not_exception (by decide) p2_83, p3_of_p2 p2_83⟩
  · -- p = 89
    exact ⟨iff_not_p2_exception (by decide) not_p2_89,
      p3_of_not_mod (by decide : ¬ 89 % 4 = 3)⟩
  · -- p = 97
    exact ⟨iff_p2_of_not_exception (by decide) p2_97, p3_of_not_mod (by decide : ¬ 97 % 4 = 3)⟩

#print axioms cert_below_100

end P2Q
