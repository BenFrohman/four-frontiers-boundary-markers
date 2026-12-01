/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Fourfrontiers.HeightDuplication
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourfrontiers.Curve3936b1TrivialTorsion

Lean 4 module. Kernel status: see the Kernel certificate CI run for this commit.

The statement `E(ℚ)_tors = {O}` is kept as an explicitly named hypothesis.
Mathlib has no Nagell–Lutz theorem, so the kernel does not discharge it.
-/

namespace Fourfrontiers.Curve3936b1

open HeightDuplication

def E : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -1
  a₃ := 0
  a₄ := 0
  a₆ := -12

def multHeight (x : ℚ) : ℕ :=
  max x.num.natAbs x.den

theorem multHeight_pos (x : ℚ) : 1 ≤ multHeight x :=
  le_max_of_le_right x.pos

theorem P0_nonsingular : E.toAffine.Nonsingular 4 6 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  exact ⟨by norm_num [E], Or.inr (by norm_num [E])⟩

def P0 : E.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some P0_nonsingular

theorem P0_ne_zero : P0 ≠ 0 := by
  simp [P0]

theorem doubling_x_eq_dupNum_div_dupDen {x y : ℚ}
    (hcurve : y ^ 2 = x ^ 3 - x ^ 2 - 12) (hy0 : y ≠ 0) :
    ((3 * x ^ 2 - 2 * x) / (2 * y)) ^ 2 + 1 - 2 * x =
      (dupNum x.num x.den : ℚ) / (dupDen x.num x.den : ℚ) := by
  have hx_den_pos : (0 : ℚ) < x.den := Nat.cast_pos.mpr x.pos
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have h1 : ((3 * x ^ 2 - 2 * x) / (2 * y)) ^ 2 + 1 - 2 * x =
      (x ^ 4 + 96 * x - 48) / (4 * (x ^ 3 - x ^ 2 - 12)) := by
    have hB : x ^ 3 - x ^ 2 - 12 ≠ 0 := by rw [← hcurve]; exact hy2
    rw [div_pow, mul_pow, hcurve]
    field_simp
    ring
  rw [h1]
  unfold dupNum dupDen
  push_cast
  have hd : (x.den : ℚ) ≠ 0 := ne_of_gt hx_den_pos
  have hB : x ^ 3 - x ^ 2 - 12 ≠ 0 := by rw [← hcurve]; exact hy2
  have hn : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  rw [hn]
  rw [div_eq_div_iff (mul_ne_zero four_ne_zero hB) (by
    intro h0
    apply mul_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 4 hd)) hB
    linear_combination h0)]
  ring

/-- Named hypothesis (conditional, not discharged): `E(ℚ)_tors = {O}` on
    `E : y² = x³ - x² - 12`. Mathlib has no Nagell–Lutz theorem. The type is
    the additive finite-order predicate, which matches the additive group
    structure on `E.toAffine.Point`. -/
def torsion_trivial : Prop :=
  ∀ (P : E.toAffine.Point), IsOfFinAddOrder P → P = 0

/-- Conditional on the named hypothesis `torsion_trivial`: the integral point
    `P0 = (4, 6)` has infinite order. -/
theorem P0_infinite_order (h : torsion_trivial) : ¬ IsOfFinAddOrder P0 := by
  intro hfin
  exact P0_ne_zero (h P0 hfin)

#print axioms P0_infinite_order

end Fourfrontiers.Curve3936b1
