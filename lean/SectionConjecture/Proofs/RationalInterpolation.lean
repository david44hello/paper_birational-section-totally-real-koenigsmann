-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Polynomial

namespace SectionConjecture

/-- The degree-four representative and its two polynomial quotients. -/
public theorem sec3_2_interpolant_exists_proof :
    ∃ a : ℚ[X], X * (X ^ 2 + 19) ∣ a - (C 4 * (1 + C (1 / 19) * X ^ 2) - C (1 / 2) * X) ∧
      (X - C 1) ^ 2 ∣ a - (X - C 1) := by
  refine ⟨C (1961 / 7600) * X ^ 4 - C (3371 / 7600) * X ^ 3 +
    C (38859 / 7600) * X ^ 2 - C (3571 / 400) * X + C 4,
    ⟨C (1961 / 7600) * X - C (3371 / 7600), ?_⟩,
    ⟨C (1961 / 7600) * X ^ 2 + C (551 / 7600) * X + C 5, ?_⟩⟩
  all_goals
    apply Polynomial.funext
    intro u
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat]
    ring

private theorem at_quadratic (a : ℚ[X])
    (ha : X * (X ^ 2 + 19) ∣ a - (C 4 * (1 + C (1 / 19) * X ^ 2) - C (1 / 2) * X))
    {L : Type*} [Field L] [CharZero L] (b : L) (hb : b ^ 2 = -19) :
    aeval b a = -b / 2 ∧ -9 * b ^ 2 / 76 = 9 / 4 ∧
      interpT (aeval b a) (-9 * b ^ 2 / 76) = 13 * b / 8 ∧
      interpJ (interpT (aeval b a) (-9 * b ^ 2 / 76)) = 81 / 64 := by
  obtain ⟨g, hg⟩ := ha
  have h := congrArg (aeval b) hg
  have hab : aeval b a = -b / 2 := by
    norm_num [hb, map_ofNat] at h
    linear_combination h
  have hy : -9 * b ^ 2 / 76 = 9 / 4 := by rw [hb]; norm_num
  have hb0 : b ≠ 0 := by intro he; rw [he] at hb; norm_num at hb
  refine ⟨hab, hy, ?_⟩
  rw [hab, hy]
  have ht : interpT (-b / 2) (9 / 4) = 13 * b / 8 := by
    unfold interpT
    field_simp
    ring_nf
    rw [hb]
    norm_num
  rw [ht]
  refine ⟨rfl, ?_⟩
  unfold interpJ
  ring_nf
  rw [hb]
  norm_num

public theorem sec3_2_values_proof (a : ℚ[X])
    (h₁ : X * (X ^ 2 + 19) ∣ a - (C 4 * (1 + C (1 / 19) * X ^ 2) - C (1 / 2) * X))
    (_h₂ : (X - C 1) ^ 2 ∣ a - (X - C 1))
    (L : Type*) [Field L] [CharZero L] (b : L) (hb : b ^ 2 = -19) :
    a.eval 0 = 4 ∧ (-9 * 0 ^ 2 / 76 : ℚ) = 0 ∧ interpT (a.eval 0) (-9 * 0 ^ 2 / 76) = 0 ∧
      interpZ (a.eval 0) (-9 * 0 ^ 2 / 76) = 4 ∧
      interpJ (interpT (a.eval 0) (-9 * 0 ^ 2 / 76)) = -16 / 27 ∧
      aeval b a = -b / 2 ∧ -9 * b ^ 2 / 76 = 9 / 4 ∧
      interpT (aeval b a) (-9 * b ^ 2 / 76) = 13 * b / 8 ∧
      interpZ (aeval b a) (-9 * b ^ 2 / 76) = 9 * b / 8 ∧
      (13 * b / 8) ^ 2 + 16 = -2187 / 64 ∧ (9 * b / 8) ^ 2 - 2 * (9 / 4) ^ 2 = -2187 / 64 ∧
      interpJ (interpT (aeval b a) (-9 * b ^ 2 / 76)) = 81 / 64 ∧
      interpJ (interpT (aeval (-b) a) (-9 * (-b) ^ 2 / 76)) = 81 / 64 := by
  -- The first congruence alone controls these three fibres.
  have h0 : a.eval 0 = 4 := by
    obtain ⟨g, hg⟩ := h₁
    have h := congrArg (eval 0) hg
    simpa [sub_eq_zero] using h
  obtain ⟨hab, hy, ht, hj⟩ := at_quadratic a h₁ b hb
  refine ⟨h0, ?_, ?_, ?_, ?_, hab, hy, ht, ?_, ?_, ?_, hj,
    (at_quadratic a h₁ (-b) (by rw [neg_sq, hb])).2.2.2⟩
  · norm_num
  · norm_num [h0, interpT]
  · norm_num [h0, interpZ, interpT]
  · norm_num [h0, interpJ, interpT]
  · rw [interpZ, ht, hab]
    ring
  · ring_nf
    rw [hb]
    norm_num
  · ring_nf
    rw [hb]
    norm_num

public theorem sec3_2_pole_proof (a : ℚ[X])
    (_h₁ : X * (X ^ 2 + 19) ∣ a - (C 4 * (1 + C (1 / 19) * X ^ 2) - C (1 / 2) * X))
    (h₂ : (X - C 1) ^ 2 ∣ a - (X - C 1)) :
    a.eval 1 = 0 ∧ (derivative a).eval 1 = 1 ∧
      (C 16 + C 2 * (C (-9 / 76) * X ^ 2) ^ 2 - a ^ 2).eval 1 ≠ 0 ∧
      a.rootMultiplicity 1 = 1 ∧
      ((C 16 + C 2 * (C (-9 / 76) * X ^ 2) ^ 2 - a ^ 2) ^ 2 + C 64 * a ^ 2).eval 1 ≠ 0 ∧
      (a ^ 2).rootMultiplicity 1 = 2 := by
  -- Only the prescribed first-order expansion at one is needed here.
  obtain ⟨g, hg⟩ := h₂
  have h : a = (X - C 1) ^ 2 * g + (X - C 1) := sub_eq_iff_eq_add.mp hg
  have h0 : a.eval 1 = 0 := by rw [h]; simp
  have h1 : (derivative a).eval 1 = 1 := by
    rw [h, pow_two]
    simp [derivative_mul]
  have ha : a ≠ 0 := by intro he; simp [he] at h1
  have hm : a.rootMultiplicity 1 = 1 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro hgt
      have hd := ((one_lt_rootMultiplicity_iff_isRoot ha).mp hgt).2
      exact one_ne_zero (h1.symm.trans hd)
    · exact (rootMultiplicity_pos ha).mpr h0
  refine ⟨h0, h1, ?_, hm, ?_, ?_⟩
  · norm_num [h0]
  · norm_num [h0]
  · rw [pow_two, rootMultiplicity_mul (mul_ne_zero ha ha), hm]

end SectionConjecture
