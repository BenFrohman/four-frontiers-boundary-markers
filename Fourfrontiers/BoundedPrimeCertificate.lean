/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Fourfrontiers.BoundedPrimeCertificate

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.
-/

namespace P2Q

/-- The cubic polynomial f(p) = p³ - p² - 12 arising from the p²q reduction. -/
def fCubic (p : ℕ) : ℕ := p ^ 3 - p ^ 2 - 12

/-- Computable trial-division check: returns true iff n is NOT of the form r² * s
    for any distinct primes r ≠ s. -/
def isNotP2Q (n : ℕ) : Bool :=
  if n ≤ 1 then true
  else
    let limit := Nat.sqrt n
    (List.range (limit + 1)).all fun r =>
      if r < 2 then true
      else if r * r ∣ n then
        let s := n / (r * r)
        if r * r * s == n ∧ r ≠ s ∧ Nat.Prime r ∧ Nat.Prime s then false
        else true
      else true

/-- Concrete computable predicate P₂ p: fCubic p avoids the p²q factorization. -/
def P2 (p : ℕ) : Prop :=
  isNotP2Q (fCubic p) = true

instance (p : ℕ) : Decidable (P2 p) :=
  inferInstanceAs (Decidable (isNotP2Q (fCubic p) = true))

/-- Concrete computable predicate P₃ p. -/
def P3 (p : ℕ) : Prop :=
  p % 4 = 3 → isNotP2Q (fCubic p) = true

instance (p : ℕ) : Decidable (P3 p) :=
  inferInstanceAs (Decidable (p % 4 = 3 → isNotP2Q (fCubic p) = true))

/-- Range check for `P2`, skipping the two known exceptions 17 and 89. -/
def checkP2Range (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun i =>
    let p := lo + i
    if p = 17 ∨ p = 89 then true
    else if Nat.Prime p then isNotP2Q (fCubic p) else true

theorem checkP2Range_spec {lo hi : ℕ} (hcheck : checkP2Range lo hi = true) :
    ∀ p, lo ≤ p → p < hi → p ≠ 17 → p ≠ 89 → Nat.Prime p → P2 p := by
  unfold checkP2Range at hcheck
  rw [List.all_eq_true] at hcheck
  intro p hlo hhi h17 h89 hpPrime
  have hmem : p - lo ∈ List.range (hi - lo) :=
    List.mem_range.mpr ((Nat.sub_lt_sub_iff_right hlo).mpr hhi)
  have hstep := hcheck (p - lo) hmem
  have hp : lo + (p - lo) = p := Nat.add_sub_of_le hlo
  have hne : ¬ (p = 17 ∨ p = 89) := fun h => h.elim h17 h89
  simp only [hp, hpPrime, hne, ↓reduceIte] at hstep
  exact hstep

lemma checkP2_0_20 : checkP2Range 0 20 = true := by decide
lemma checkP2_20_40 : checkP2Range 20 40 = true := by decide
lemma checkP2_40_60 : checkP2Range 40 60 = true := by decide
lemma checkP2_60_80 : checkP2Range 60 80 = true := by decide
lemma checkP2_80_100 : checkP2Range 80 100 = true := by decide

lemma prime_17 : Nat.Prime 17 := by decide
lemma prime_89 : Nat.Prime 89 := by decide
lemma not_p2_17 : ¬ P2 17 := by decide
lemma not_p2_89 : ¬ P2 89 := by decide

theorem p2_holds_except_17_89 :
    ∀ p < 100, Nat.Prime p → p ≠ 17 → p ≠ 89 → P2 p := by
  intro p hpB hpPrime h17 h89
  rcases Nat.lt_or_ge p 20 with h20 | h20
  · exact checkP2Range_spec checkP2_0_20 (Nat.zero_le p) h20 h17 h89 hpPrime
  rcases Nat.lt_or_ge p 40 with h40 | h40
  · exact checkP2Range_spec checkP2_20_40 h20 h40 h17 h89 hpPrime
  rcases Nat.lt_or_ge p 60 with h60 | h60
  · exact checkP2Range_spec checkP2_40_60 h40 h60 h17 h89 hpPrime
  rcases Nat.lt_or_ge p 80 with h80 | h80
  · exact checkP2Range_spec checkP2_60_80 h60 h80 h17 h89 hpPrime
  exact checkP2Range_spec checkP2_80_100 h80 hpB h17 h89 hpPrime

/-- Among primes `p < 100`, `P2` fails exactly at `p = 17` and `p = 89` and holds
    at every other such prime; `P3` holds at every prime `p < 100`. -/
theorem cert_below_100 :
    (∀ p < 100, Nat.Prime p → ((p = 17 ∨ p = 89) ↔ ¬ P2 p) ∧ P3 p) ∧
      Nat.Prime 17 ∧ Nat.Prime 89 := by
  refine ⟨?_, prime_17, prime_89⟩
  intro p hpB hpPrime
  refine ⟨?iff, ?p3⟩
  · constructor
    · intro hp
      rcases hp with rfl | rfl
      · exact not_p2_17
      · exact not_p2_89
    · intro hnot
      by_cases h17 : p = 17
      · exact Or.inl h17
      · by_cases h89 : p = 89
        · exact Or.inr h89
        · exact (hnot (p2_holds_except_17_89 p hpB hpPrime h17 h89)).elim
  · intro hpmod
    by_cases h17 : p = 17
    · subst h17
      exact (by decide : ¬ 17 % 4 = 3) hpmod
    · by_cases h89 : p = 89
      · subst h89
        exact (by decide : ¬ 89 % 4 = 3) hpmod
      · exact p2_holds_except_17_89 p hpB hpPrime h17 h89

#print axioms cert_below_100

end P2Q
