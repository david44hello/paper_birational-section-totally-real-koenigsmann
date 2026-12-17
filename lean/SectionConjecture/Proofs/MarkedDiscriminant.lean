-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Discriminant of the marked sextic

Use homogeneous coordinates (s, v, u) on the conic. A sequence of scaled
polynomial divisions gives the resultant of the sextic and its derivative
divided by six. Doing this calculation first over a polynomial ring allows
specialization even where an intermediate leading coefficient vanishes.
-/

open Polynomial
namespace SectionConjecture

noncomputable section
namespace SexticResultant

variable {R : Type*} [CommRing R] [IsDomain R]

/-- One division with specified degree bounds. -/
private theorem step (n : ℕ) (f g r q : R[X]) (a c w z : R)
    (hg : g.natDegree ≤ n + 1) (hr : r.natDegree ≤ n) (hq : q.natDegree ≤ 1)
    (ha : g.coeff (n+1) = a) (hne : a ≠ 0)
    (h : C (a ^ 2) * f = C c * r + g * q)
    (prev : resultant g r (n+1) n = w)
    (last : (a ^ 2) ^ (n+1) * z = a ^ 2 * (c ^ (n+1) * w)) :
    resultant f g (n+2) (n+1) = z := by
  have hsign : (-1 : R) ^ (n * (n + 1)) = 1 :=
    by
      obtain ⟨m, hm⟩ := Nat.two_dvd_mul_add_one n
      rw [hm, pow_mul]
      simp
  have hsign' : (-1 : R) ^ ((n + 1) * 2) = 1 := by rw [mul_comm, pow_mul]; simp
  apply mul_left_cancel₀ (pow_ne_zero (n+1) (pow_ne_zero 2 hne))
  rw [last, ← resultant_C_mul_left, h,
    resultant_add_mul_left _ _ _ _ _ (by omega) hg,
    resultant_add_left_deg (C c * r) g n (n+1) 2 ((natDegree_C_mul_le _ _).trans hr),
    hsign', one_mul, ha, resultant_C_mul_left, resultant_comm r g, hsign, one_mul, prev]

variable (s v u : R)
private def f1 : R[X] :=
  C (-11 * v) +
  C (4 * (33 * s - 49 * u)) * X

private def f2 : R[X] :=
  C (45 * s ^ 2 + 80 * s * u + 16 * u ^ 2) +
  C (-2 * v * (33 * s + 4 * u)) * X +
  C (99 * s ^ 2 - 488 * s * u + 16 * u ^ 2) * X ^ 2

private def f3 : R[X] :=
  C (v * (s + 2 * u)) +
  C (-2 * (6 * s ^ 2 + s * u - 32 * u ^ 2)) * X +
  C (v * (3 * s - 14 * u)) * X ^ 2 +
  C (2 * (9 * s ^ 2 + 11 * s * u + 16 * u ^ 2)) * X ^ 3

private def f4 : R[X] :=
  C (3 * s ^ 2 - 8 * u ^ 2) +
  C (-4 * v * (s - 2 * u)) * X +
  C (2 * (3 * s ^ 2 - 20 * s * u + 24 * u ^ 2)) * X ^ 2 +
  C (4 * v * (s + 2 * u)) * X ^ 3 +
  C (3 * s ^ 2 - 8 * s * u - 8 * u ^ 2) * X ^ 4

private def f5 : R[X] :=
  C (v) +
  C (28 * u - 9 * s) * X +
  C (-2 * v) * X ^ 2 +
  C (2 * (9 * s + 28 * u)) * X ^ 3 +
  C (5 * v) * X ^ 4 +
  C (3 * s - 4 * u) * X ^ 5

private def f6 : R[X] :=
  C (-(4 * u + 3 * s)) +
  C (6 * v) * X +
  C (3 * (28 * u - 9 * s)) * X ^ 2 +
  C (-4 * v) * X ^ 3 +
  C (3 * (28 * u + 9 * s)) * X ^ 4 +
  C (6 * v) * X ^ 5 +
  C (3 * s - 4 * u) * X ^ 6

variable (hv : v ^ 2 = 9 * s ^ 2 - 32 * u ^ 2)

include hv in
set_option maxHeartbeats 1200000 in
private theorem res1
    (h1 : (4 * (33 * s - 49 * u)) ≠ 0) :
    resultant (f2 s v u) (f1 s v u) 2 1 =
      3 * (99 * s ^ 2 - 488 * s * u + 16 * u ^ 2) ^ 2 := by
  refine step 0 _ _ (C 1)
    (C (-v * (7623 * s ^ 2 - 6512 * s * u - 1744 * u ^ 2)) +
      C ((4 * (33 * s - 49 * u)) * (99 * s ^ 2 - 488 * s * u + 16 * u ^ 2)) * X)
    _ (3 * (99 * s ^ 2 - 488 * s * u + 16 * u ^ 2) ^ 2) (1) _ ?_ ?_ ?_ ?_ h1 ?_ ?_ ?_
  · unfold f1
    compute_degree!
  · simp
  · compute_degree!
  · unfold f1
    compute_degree!
  · have e := congrArg (C : R →+* R[X]) hv
    simp only [f2, f1, map_one, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat] at e ⊢
    linear_combination (-83853 * C s ^ 2 + 71632 * C s * C u + 19184 * C u ^ 2) * e
  · simp
  · ring

include hv in
set_option maxHeartbeats 1200000 in
private theorem res2
    (h1 : (4 * (33 * s - 49 * u)) ≠ 0)
    (h2 : (99 * s ^ 2 - 488 * s * u + 16 * u ^ 2) ≠ 0) :
    resultant (f3 s v u) (f2 s v u) 3 2 =
      768 * s ^ 2 * (2 * (9 * s ^ 2 + 11 * s * u + 16 * u ^ 2)) ^ 4 := by
  refine step 1 _ _ (f1 s v u)
    (C (v * (1485 * s ^ 3 - 1254 * s ^ 2 * u + 9168 * s * u ^ 2 + 32 * u ^ 3)) +
      C ((99 * s ^ 2 - 488 * s * u + 16 * u ^ 2) * (2 * (9 * s ^ 2 + 11 * s * u + 16 * u ^ 2))) * X)
    _ (16 * s * (2 * (9 * s ^ 2 + 11 * s * u + 16 * u ^ 2)) ^ 2) (3 * (99 * s ^ 2 - 488 * s * u + 16 * u ^ 2) ^ 2) _ ?_ ?_ ?_ ?_ h2 ?_ ?_ ?_
  · unfold f2
    compute_degree!
  · unfold f1
    compute_degree!
  · compute_degree!
  · unfold f2
    compute_degree!
  · have e := congrArg (C : R →+* R[X]) hv
    simp only [f3, f2, f1, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat] at e ⊢
    linear_combination (2 * X * (33 * C s + 4 * C u) * (1485 * C s ^ 3 - 1254 * C s ^ 2 * C u + 9168 * C s * C u ^ 2 + 32 * C u ^ 3)) * e
  · exact res1 s v u hv h1
  · ring

include hv in
set_option maxHeartbeats 1200000 in
private theorem res3
    (h1 : (4 * (33 * s - 49 * u)) ≠ 0)
    (h2 : (99 * s ^ 2 - 488 * s * u + 16 * u ^ 2) ≠ 0)
    (h3 : (2 * (9 * s ^ 2 + 11 * s * u + 16 * u ^ 2)) ≠ 0) :
    resultant (f4 s v u) (f3 s v u) 4 3 =
      768 * s ^ 2 * (3 * s ^ 2 - 8 * s * u - 8 * u ^ 2) ^ 6 := by
  refine step 2 _ _ (f2 s v u)
    (C (v * (63 * s ^ 3 + 298 * s ^ 2 * u + 216 * s * u ^ 2 + 144 * u ^ 3)) +
      C ((2 * (9 * s ^ 2 + 11 * s * u + 16 * u ^ 2)) * (3 * s ^ 2 - 8 * s * u - 8 * u ^ 2)) * X)
    _ ((3 * s ^ 2 - 8 * s * u - 8 * u ^ 2) ^ 2) (768 * s ^ 2 * (2 * (9 * s ^ 2 + 11 * s * u + 16 * u ^ 2)) ^ 4) _ ?_ ?_ ?_ ?_ h3 ?_ ?_ ?_
  · unfold f3
    compute_degree!
  · unfold f2
    compute_degree!
  · compute_degree!
  · unfold f3
    compute_degree!
  · have e := congrArg (C : R →+* R[X]) hv
    simp only [f4, f3, f2, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat] at e ⊢
    linear_combination (-(X ^ 2 * (3 * C s - 14 * C u) + C s + 2 * C u) * (63 * C s ^ 3 + 298 * C s ^ 2 * C u + 216 * C s * C u ^ 2 + 144 * C u ^ 3)) * e
  · exact res2 s v u hv h1 h2
  · ring

include hv in
set_option maxHeartbeats 1200000 in
private theorem res4
    (h1 : (4 * (33 * s - 49 * u)) ≠ 0)
    (h2 : (99 * s ^ 2 - 488 * s * u + 16 * u ^ 2) ≠ 0)
    (h3 : (2 * (9 * s ^ 2 + 11 * s * u + 16 * u ^ 2)) ≠ 0)
    (h4 : (3 * s ^ 2 - 8 * s * u - 8 * u ^ 2) ≠ 0) :
    resultant (f5 s v u) (f4 s v u) 5 4 =
      805306368 * s ^ 6 * u ^ 4 * (3 * s - 4 * u) ^ 4 := by
  refine step 3 _ _ (f3 s v u)
    (C (v * (3 * s ^ 2 - 48 * s * u - 8 * u ^ 2)) +
      C ((3 * s ^ 2 - 8 * s * u - 8 * u ^ 2) * (3 * s - 4 * u)) * X)
    _ (32 * s * u * (3 * s - 4 * u)) (768 * s ^ 2 * (3 * s ^ 2 - 8 * s * u - 8 * u ^ 2) ^ 6) _ ?_ ?_ ?_ ?_ h4 ?_ ?_ ?_
  · unfold f4
    compute_degree!
  · unfold f3
    compute_degree!
  · compute_degree!
  · unfold f4
    compute_degree!
  · have e := congrArg (C : R →+* R[X]) hv
    simp only [f5, f4, f3, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat] at e ⊢
    linear_combination (-4 * X * (3 * C s ^ 2 - 48 * C s * C u - 8 * C u ^ 2) * (X ^ 2 * (C s + 2 * C u) - C s + 2 * C u)) * e
  · exact res3 s v u hv h1 h2 h3
  · ring

include hv in
set_option maxHeartbeats 1200000 in
private theorem res5
    (h1 : (4 * (33 * s - 49 * u)) ≠ 0)
    (h2 : (99 * s ^ 2 - 488 * s * u + 16 * u ^ 2) ≠ 0)
    (h3 : (2 * (9 * s ^ 2 + 11 * s * u + 16 * u ^ 2)) ≠ 0)
    (h4 : (3 * s ^ 2 - 8 * s * u - 8 * u ^ 2) ≠ 0)
    (h5 : (3 * s - 4 * u) ≠ 0) :
    resultant (f6 s v u) (f5 s v u) 6 5 =
      -6262062317568 * s ^ 6 * u ^ 4 * (3 * s - 4 * u) := by
  refine step 4 _ _ (f4 s v u)
    (C (v * (3 * s - 4 * u)) +
      C ((3 * s - 4 * u) * (3 * s - 4 * u)) * X)
    _ (-6 * (3 * s - 4 * u)) (805306368 * s ^ 6 * u ^ 4 * (3 * s - 4 * u) ^ 4) _ ?_ ?_ ?_ ?_ h5 ?_ ?_ ?_
  · unfold f5
    compute_degree!
  · unfold f4
    compute_degree!
  · compute_degree!
  · unfold f5
    compute_degree!
  · have e := congrArg (C : R →+* R[X]) hv
    simp only [f6, f5, f4, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat] at e ⊢
    linear_combination (-(3 * C s - 4 * C u) * (5 * X ^ 4 - 2 * X ^ 2 + 1)) * e
  · exact res4 s v u hv h1 h2 h3 h4
  · ring


variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
private theorem scaled_eval (t a s v : k) (hs : t ^ 2 + 32 = a * s)
    (hv : 3 * (t ^ 2 - 32) = a * v) (hu : 6 * t = a) :
    (f6 (X ^ 2 + 32) (3 * (X ^ 2 - 32)) (6 * X)).map (evalRingHom t) =
      C a * f6 s v 1 ∧
    (f5 (X ^ 2 + 32) (3 * (X ^ 2 - 32)) (6 * X)).map (evalRingHom t) =
      C a * f5 s v 1 := by
  generalize hS : (X ^ 2 + 32 : k[X]) = S
  generalize hV : (3 * (X ^ 2 - 32) : k[X]) = V
  generalize hU : (6 * X : k[X]) = U
  have es : evalRingHom t S = a * s := by rw [← hS]; simp [hs]
  have ev : evalRingHom t V = a * v := by rw [← hV]; simp [hv]
  have eu : evalRingHom t U = a := by rw [← hU]; simp [hu]
  simp only [f5, f6, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  simp only [map_mul, map_neg, map_sub, map_add, map_ofNat, map_one, es, ev, eu]
  constructor <;> ring

/-- Parametrize the conic before doing any cancellation and only then specialize. -/
private theorem specialized (s v : k) (h : v ^ 2 = 9 * s ^ 2 - 32) :
    resultant (f6 s v 1) (f5 s v 1) 6 5 =
      -6262062317568 * s ^ 6 * (3 * s - 4) := by
  let S := (X ^ 2 + 32 : k[X])
  let V := (3 * (X ^ 2 - 32) : k[X])
  let U := (6 * X : k[X])
  have hpar : V ^ 2 = 9 * S ^ 2 - 32 * U ^ 2 := by dsimp [V,S,U]; ring
  have r := res5 S V U hpar
  have test (p : k[X]) (hp : p.eval 0 ≠ 0) : p ≠ 0 := by
    intro e
    simp [e] at hp
  have hr : resultant (f6 S V U) (f5 S V U) 6 5 =
      -6262062317568 * S ^ 6 * U ^ 4 * (3 * S - 4 * U) := by
    apply r <;> apply test <;> norm_num [S, U, eval_ofNat]
  let t := 3 * s + v
  let a := 6 * t
  have hs : t ^ 2 + 32 = a * s := by dsimp [a,t]; linear_combination h
  have hv : 3 * (t ^ 2 - 32) = a * v := by dsimp [a,t]; linear_combination -3 * h
  have ha : a ≠ 0 := by
    intro e
    have ht : t = 0 := (mul_eq_zero.mp e).resolve_left (by norm_num)
    rw [ht, e] at hs
    norm_num at hs
  have he := congrArg (evalRingHom t) hr
  obtain ⟨h6,h5⟩ := scaled_eval t a s v hs hv rfl
  have es : evalRingHom t S = a * s := by simp [S, hs]
  have eu : evalRingHom t U = a := by simp [U, a]
  rw [← resultant_map_map, h6, h5, resultant_C_mul_left, resultant_C_mul_right] at he
  simp only [map_mul, map_pow, map_neg, map_sub, map_ofNat, es, eu] at he
  apply mul_left_cancel₀ (pow_ne_zero 11 ha)
  linear_combination he

omit [CharZero k] in
private theorem form_eq (s v : k) :
    sexticPoly (sexticG s v) = f6 s v 1 := by
  simp only [sexticPoly, sexticG, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ, Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty,
    Nat.reduceAdd, Nat.reduceSub, f6, mul_one, sub_eq_neg_add, add_comm]
  ring

omit [CharZero k] in
private theorem deriv_eq (s v : k) : derivative (f6 s v 1) = C 6 * f5 s v 1 := by
  simp only [f6, f5, derivative_add, derivative_C, derivative_C_mul, derivative_X,
    derivative_X_pow, Nat.reduceSub, Nat.cast_ofNat]
  simp only [map_add, map_mul, map_sub, map_neg, map_one, map_ofNat]
  ring

end SexticResultant
end

open SexticResultant

public theorem sec3_4_G_discr_proof {k : Type*} [Field k] [CharZero k] (s v x : k)
    (hs : s ^ 2 = x) (hv : v ^ 2 = 9 * x - 32) (hl : -4 + 3 * s ≠ 0) :
    (sexticPoly (sexticG s v)).discr = 2 ^ 39 * 3 ^ 12 * x ^ 3 := by
  subst x
  rw [form_eq]
  have hn : 3 * s - 4 ≠ 0 := by rw [sub_eq_neg_add]; exact hl
  have hdeg : (f6 s v 1).natDegree = 6 := by
    unfold f6
    compute_degree!
  have hlead : (f6 s v 1).leadingCoeff = 3 * s - 4 := by
    rw [← coeff_natDegree, hdeg]
    unfold f6
    compute_degree!
  have hr := resultant_deriv (f := f6 s v 1)
    (natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; decide))
  rw [hdeg, hlead, deriv_eq, resultant_C_mul_right] at hr
  change (6 : k) ^ 6 * resultant (f6 s v 1) (f5 s v 1) 6 5 =
    (-1) ^ 15 * (3 * s - 4) * (f6 s v 1).discr at hr
  rw [specialized _ _ hv] at hr
  apply mul_left_cancel₀ hn
  linear_combination hr

end SectionConjecture
