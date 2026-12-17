-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

namespace SectionConjecture

variable {k : Type*} [Field k] [CharZero k]

private theorem leading_ne (r : k) (hr : r ^ 2 = 2) : 1 + r ≠ 0 := by
  intro he
  have : r = -1 := by linear_combination he
  rw [this] at hr
  norm_num at hr

private theorem degree24 (r : k) (hr : r ^ 2 = 2) : (cubicFm24 r).degree = 3 := by
  simp only [cubicFm24, sub_eq_add_neg, ← neg_mul, ← map_neg]
  exact degree_cubic (leading_ne r hr)

private theorem degree19 (b : k) : (cubicFm19 b).degree = 3 := by
  simp only [cubicFm19, sub_eq_add_neg, ← neg_mul, ← map_neg]
  exact degree_cubic (by norm_num)

private theorem disc24 (r : k) (hr : r ^ 2 = 2) :
    (cubicFm24 r).discr = 2 ^ 14 * 3 ^ 3 := by
  rw [discr_of_degree_eq_three (degree24 r hr)]
  simp only [cubicFm24, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
  ring_nf
  rw [show r ^ 4 = 4 by rw [show 4 = 2 * 2 from rfl, pow_mul, hr]; norm_num, hr]
  norm_num

private theorem disc19 (b : k) (hb : b ^ 2 = -19) :
    (cubicFm19 b).discr = 13824 ^ 2 := by
  rw [discr_of_degree_eq_three (degree19 b)]
  simp only [cubicFm19, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
  ring_nf
  rw [show b ^ 4 = 361 by rw [show 4 = 2 * 2 from rfl, pow_mul, hb]; norm_num, hb]
  norm_num

public theorem sec3_3_cubic_discr_proof {k : Type*} [Field k] [CharZero k] (r b : k) (hr : r ^ 2 = 2)
    (hb : b ^ 2 = -19) :
    (cubicFm24 r).discr = 2 ^ 14 * 3 ^ 3 ∧ (cubicFm19 b).discr = 13824 ^ 2 := by
  exact ⟨disc24 r hr, disc19 b hb⟩

omit [CharZero k] in
private theorem reverse_cubic (a b c d : k) (ha : a ≠ 0) :
    (C a * X ^ 3 - C b * X ^ 2 - C c * X + C d).reverse =
      C d * X ^ 3 - C c * X ^ 2 - C b * X + C a := by
  have hd : (C a * X ^ 3 - C b * X ^ 2 - C c * X + C d).natDegree = 3 := by
    simp only [sub_eq_add_neg, ← neg_mul, ← map_neg]
    exact natDegree_cubic ha
  rw [reverse, hd]
  simp only [pow_one, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_C,
    show revAt 3 2 = 1 from rfl, show revAt 3 3 = 0 from rfl, pow_zero, mul_one]
  have hr : reflect 3 (C c * X) = C c * X ^ 2 := by
    simpa only [pow_one, show revAt 3 1 = 2 from rfl] using
      (reflect_C_mul_X_pow (c := c) 3 1)
  rw [hr]
  ring

private theorem j24 (r : k) (hr : r ^ 2 = 2) :
    cubicJInv (cubicFm24 r) = 1728 * (1399 - 988 * r) := by
  rw [cubicJInv, disc24 r hr]
  simp only [cubicFm24, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ (leading_ne r hr)) (by norm_num))]
  ring_nf
  have h3 : r ^ 3 = 2 * r := by rw [pow_succ, hr]
  have h4 : r ^ 4 = 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hr]; norm_num
  have h5 : r ^ 5 = 4 * r := by rw [pow_succ, h4]
  have h6 : r ^ 6 = 8 := by rw [pow_mul r 2 3, hr]; norm_num
  simp only [hr, h3, h4, h5, h6]
  ring

private theorem j19 (b : k) (hb : b ^ 2 = -19) :
    cubicJInv (cubicFm19 b) = -96 ^ 3 := by
  rw [cubicJInv, disc19 b hb]
  simp only [cubicFm19, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
  ring_nf
  have h4 : b ^ 4 = 361 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hb]; norm_num
  have h6 : b ^ 6 = -6859 := by rw [pow_mul b 2 3, hb]; norm_num
  simp only [hb, h4, h6]
  ring

public theorem sec3_3_j_invariants_proof {k : Type*} [Field k] [CharZero k] (r b : k) (hr : r ^ 2 = 2)
    (hb : b ^ 2 = -19) :
    cubicJInv (cubicFm24 r) = 1728 * (1399 - 988 * r) ∧
      cubicJInv (cubicFm24 r).reverse = 1728 * (1399 + 988 * r) ∧
      cubicJInv (cubicFm19 b) = -96 ^ 3 ∧ cubicJInv (cubicFm19 b).reverse = -96 ^ 3 := by
  have r24 : (cubicFm24 r).reverse = cubicFm24 (-r) := by
    unfold cubicFm24
    rw [reverse_cubic _ _ _ _ (leading_ne r hr)]
    simp [sub_eq_add_neg]
  have r19 : (cubicFm19 b).reverse = cubicFm19 (-b) := by
    unfold cubicFm19
    rw [reverse_cubic _ _ _ _ (by norm_num)]
    simp [sub_eq_add_neg]
  rw [r24, r19]
  refine ⟨j24 r hr, ?_, j19 b hb, j19 (-b) (by rw [neg_sq, hb])⟩
  rw [j24 (-r) (by rw [neg_sq, hr])]
  ring

public theorem sec3_4_first_comparison_proof {k : Type*} [Field k] [CharZero k] (r : k) (hr : r ^ 2 = 2) :
    (4 * r / 3) ^ 2 = -6 * (-16 / 27 : k) ∧ 9 * (4 * r / 3) ^ 2 - 32 = 0 ∧
      sexticPoly (sexticG (4 * r / 3) 0) = C (-4) * ((cubicFm24 r).comp (X ^ 2)).reverse := by
  have hs : (4 * r / 3) ^ 2 = -6 * (-16 / 27 : k) := by
    rw [div_pow, mul_pow, hr]
    norm_num
  refine ⟨hs, by rw [hs]; norm_num, ?_⟩
  rw [reverse, natDegree_comp, natDegree_eq_of_degree_eq_some (degree24 _ hr), natDegree_X_pow]
  simp only [cubicFm24, add_comp, sub_comp, mul_comp, pow_comp, C_comp, X_comp, ← pow_mul,
    reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_C, show revAt (3 * 2) (2 * 3) = 0 from rfl,
    show revAt (3 * 2) (2 * 2) = 2 from rfl, show revAt (3 * 2) 2 = 4 from rfl]
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  apply Polynomial.funext
  intro z
  simp [sexticPoly, sexticG, Fin.sum_univ_succ]
  ring

end SectionConjecture
