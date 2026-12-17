-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.ComputeDegree
import SectionConjecture.Proofs.MarkedDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial
namespace SectionConjecture
variable {k : Type*} [Field k]

/-- Substitution of a square doubles each contribution to the resultant. -/
private theorem resultant_pair_split [IsAlgClosed k] (f g : k[X]) (hf : f.Splits)
    (h : f ≠ 0) :
    resultant (f.comp (X ^ 2)) (g.comp (X ^ 2)) =
      (resultant f g) ^ 2 := by
  induction hf using Submonoid.closure_induction with
  | mem p hp =>
    obtain (⟨a, rfl⟩ | ⟨a, rfl⟩) := hp
    · rw [C_comp, natDegree_C, resultant_C_zero_left, resultant_C_zero_left, natDegree_comp,
        natDegree_X_pow, pow_mul]
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (by decide : 0 < 2)
      have he : (X ^ 2 + C a) = (X - C r) * (X + C r) := by
        rw [mul_comm, ← sq_sub_sq, ← map_pow, hr, map_neg, sub_neg_eq_add]
      have hd : (X + C a).natDegree = 1 := natDegree_X_add_C _
      rw [natDegree_comp, hd, natDegree_X_pow, add_comp, X_comp, C_comp,
        resultant_X_add_C_left _ _ _ le_rfl, he]
      have hm := resultant_mul_left (X - C r) (X + C r) (g.comp (X ^ 2)) _ le_rfl
      rw [natDegree_X_sub_C, natDegree_X_add_C, resultant_X_sub_C_left _ _ _ le_rfl,
        resultant_X_add_C_left _ _ _ le_rfl] at hm
      rw [hm, eval_comp, eval_comp, eval_pow, eval_pow, eval_X, eval_X, neg_sq, hr, pow_two]
  | one => simp
  | mul x y _ _ hx hy =>
    have hx0 := left_ne_zero_of_mul h
    have hy0 := right_ne_zero_of_mul h
    have ht : (x.comp (X ^ 2)).natDegree + (y.comp (X ^ 2)).natDegree =
        (x * y).natDegree * (X ^ 2 : k[X]).natDegree := by
      rw [natDegree_comp, natDegree_comp, natDegree_mul hx0 hy0, add_mul]
    rw [natDegree_comp (p := x * y), ← ht, mul_comp, resultant_mul_left _ _ _ _ le_rfl,
      hx hx0, hy hy0, natDegree_mul hx0 hy0, resultant_mul_left _ _ _ _ le_rfl, mul_pow]

private theorem resultant_pair (f g : k[X]) (h : f ≠ 0) :
    resultant (f.comp (X ^ 2)) (g.comp (X ^ 2)) = (resultant f g) ^ 2 := by
  let φ := algebraMap k (AlgebraicClosure k)
  apply φ.injective
  have hs := resultant_pair_split (f.map φ) (g.map φ) (IsAlgClosed.splits _)
    (by simpa using h)
  rw [map_pow, ← resultant_map_map, ← resultant_map_map, map_comp, map_comp, Polynomial.map_pow,
    map_X]
  simpa only [natDegree_comp, natDegree_X_pow, natDegree_map_eq_of_injective φ.injective] using hs

public theorem sec3_4_even_discr_proof {k : Type*} [Field k] [CharZero k] (f : k[X])
    (hf : f.natDegree = 3) :
    (f.comp (X ^ 2)).discr = -64 * f.coeff 3 * f.coeff 0 * f.discr ^ 2 := by
  let P := f.comp (X ^ 2)
  let Q := f.derivative.comp (X ^ 2)
  have hp : P.natDegree = 6 := by unfold P; rw [natDegree_comp, hf, natDegree_X_pow]
  have hq : Q.natDegree = 4 := by
    unfold Q
    rw [natDegree_comp, natDegree_derivative, hf, natDegree_X_pow]
  have hl : P.leadingCoeff = f.coeff 3 := by
    unfold P
    rw [leadingCoeff_comp (by simp), leadingCoeff_X_pow, one_pow, mul_one,
      ← coeff_natDegree, hf]
  have h0 : P.coeff 0 = f.coeff 0 := by simp [P, coeff_zero_eq_eval_zero]
  have hne : f ≠ 0 := by intro he; simp [he] at hf
  have ha : f.coeff 3 ≠ 0 := by rw [← hf, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hne
  have hderiv : derivative P = C 2 * (X * Q) := by
    unfold P Q
    rw [derivative_comp, derivative_X_pow, mul_assoc]
    simp
  have h1 := resultant_deriv (f := P) (natDegree_pos_iff_degree_pos.mp (by rw [hp]; decide))
  have h2 := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp (by rw [hf]; decide))
  have h3 := resultant_pair f f.derivative hne
  change resultant P Q _ _ = _ at h3
  rw [natDegree_derivative, hf] at h3
  rw [← coeff_natDegree, hf] at h2
  rw [hp, hl, hderiv, resultant_C_mul_right] at h1
  have hm := resultant_mul_right P X Q P.natDegree le_rfl
  rw [natDegree_X, hq, hp] at hm
  have hx := resultant_X_pow_right P P.natDegree 1 le_rfl
  rw [pow_one, hp, h0] at hx
  rw [hp, hq] at h3
  rw [hm, hx, h3, h2] at h1
  apply mul_left_cancel₀ ha
  change f.coeff 3 * P.discr = _
  norm_num at h1
  linear_combination h1


/-- At the second discriminant the leading coefficient cannot vanish. -/
public theorem sec3_4_discr_comparison_proof {k : Type*} [Field k] [CharZero k] (s v b : k)
    (hs : s ^ 2 = -243 / 32) (hv : v ^ 2 = 9 * (-243 / 32) - 32) (hb : b ^ 2 = -19) :
    (sexticPoly (sexticG s v)).discr = -(2 ^ 24 * 3 ^ 27) ∧
      (sexticPoly (sexticGprime b)).discr = -(2 ^ 44 * 3 ^ 12) ∧
      (sexticPoly (sexticG s v)).discr =
        (27 / 16) ^ 5 * (sexticPoly (sexticGprime b)).discr := by
  have hl : -4 + 3 * s ≠ 0 := by
    intro he
    have h : s = 4 / 3 := by linear_combination he / 3
    rw [h] at hs
    norm_num at hs
  have hG : (sexticPoly (sexticG s v)).discr = -(2 ^ 24 * 3 ^ 27) := by
    rw [sec3_4_G_discr_proof s v _ hs hv hl]
    norm_num
  have hG' : (sexticPoly (sexticGprime b)).discr = -(2 ^ 44 * 3 ^ 12) := by
    have he : sexticPoly (sexticGprime b) = (cubicFm19 b).comp (X ^ 2) := by
      simp [sexticPoly, sexticGprime, Fin.sum_univ_succ, cubicFm19, add_comp, sub_comp,
        mul_comp, pow_comp]
      ring
    have hd : (cubicFm19 b).natDegree = 3 := by
      unfold cubicFm19
      compute_degree!
    rw [he, sec3_4_even_discr_proof _ hd,
      discr_of_degree_eq_three ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 3)).mpr hd)]
    simp only [cubicFm19, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
    have hd4 : b ^ 4 = 361 := by rw [pow_mul b 2 2, hb]; norm_num
    have hd6 : b ^ 6 = -6859 := by rw [pow_mul b 2 3, hb]; norm_num
    have hd8 : b ^ 8 = 130321 := by rw [pow_mul b 2 4, hb]; norm_num
    ring_nf
    rw [hd8, hd6, hd4, hb]
    norm_num
  refine ⟨hG, hG', ?_⟩
  rw [hG, hG']
  norm_num

end SectionConjecture
