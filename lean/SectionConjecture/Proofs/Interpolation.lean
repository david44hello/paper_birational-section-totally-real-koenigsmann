-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recovering coordinates from norms of translates

Compare two products on translates along rational lines. At the zero of one
numerator, matching is forced by varying the base point of the line. To descend
a coordinate, compare it under pairs of embeddings agreeing on the base field.
-/

open Filter Polynomial
open scoped TensorProduct

namespace SectionConjecture.Interpolation

variable {F E D W : Type} [Field F] [CharZero F] [Field E] [Field D] [Field W]

/-- Two field extensions can be compared over their common base. -/
private theorem amalgamate {A B C : Type} [Field A] [Field B] [Field C]
    (f : A →+* B) (g : A →+* C) :
    ∃ (K : Type) (_ : Field K) (i : B →+* K) (j : C →+* K), i.comp f = j.comp g := by
  let := f.toAlgebra
  let := g.toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (B ⊗[A] C)
  let K := (B ⊗[A] C) ⧸ m
  let : Field K := Ideal.Quotient.field m
  let q := IsScalarTower.toAlgHom A (B ⊗[A] C) K
  let i := q.comp (Algebra.TensorProduct.includeLeft : B →ₐ[A] _)
  let j := q.comp (Algebra.TensorProduct.includeRight : C →ₐ[A] _)
  exact ⟨K, inferInstance, i.toRingHom, j.toRingHom,
    i.comp_algebraMap.trans j.comp_algebraMap.symm⟩

/-- A coordinate on which all such embeddings agree descends in characteristic zero.
Only the extension it generates has to be tested for pure inseparability. -/
private theorem descend (τ : F →+* E) (x : E)
    (h : ∀ (K : Type) [Field K] (i j : E →+* K), i.comp τ = j.comp τ → i x = j x) :
    ∃ a, τ a = x := by
  let := τ.toAlgebra
  let A := IntermediateField.adjoin F ({x} : Set E)
  let z : A := ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩
  have hpi : IsPurelyInseparable F A := by
    apply (isPurelyInseparable_iff_subsingleton_emb F A).mpr
    constructor
    intro f g
    obtain ⟨B, _, i, u, hi⟩ := amalgamate A.val.toRingHom f.toRingHom
    obtain ⟨C, _, j, v, hj⟩ := amalgamate A.val.toRingHom g.toRingHom
    obtain ⟨K, _, p, q, hp⟩ := amalgamate u v
    have agree : (p.comp i).comp τ = (q.comp j).comp τ := by
      ext a
      have u1 := DFunLike.congr_fun hi (algebraMap F A a)
      have v1 := DFunLike.congr_fun hj (algebraMap F A a)
      change i (τ a) = u (f _) at u1
      change j (τ a) = v (g _) at v1
      change p (i (τ a)) = q (j (τ a))
      rw [u1, v1, f.commutes, g.commutes]
      exact DFunLike.congr_fun hp _
    have hz := h K (p.comp i) (q.comp j) agree
    change p ((i.comp A.val.toRingHom) z) = q ((j.comp A.val.toRingHom) z) at hz
    rw [hi, hj] at hz
    change (p.comp u) (f z) = (q.comp v) (g z) at hz
    rw [hp] at hz
    apply IntermediateField.adjoin_algHom_ext F
    rintro y (rfl : y = x)
    exact (q.comp v).injective hz
  obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem F 1 z
  simp only [one_pow, pow_one] at hn
  obtain ⟨a, ha⟩ := hn
  exact ⟨a, congrArg A.val ha⟩

variable [CharZero W]

/-- A nonzero affine expression on a rational line has at most one zero. -/
private theorem line_ne (c d : W) (h : c ≠ 0 ∨ d ≠ 0) :
    ∀ᶠ t : ℚ in cofinite, c + t * d ≠ 0 := by
  by_cases hd : d = 0
  · exact Eventually.of_forall fun t => by simpa [hd] using h.resolve_right (not_ne_iff.mpr hd)
  have inj : Function.Injective (fun t : ℚ => c + (t : W) * d) := fun _ _ ht =>
    Rat.cast_injective (mul_right_cancel₀ hd (add_left_cancel ht))
  exact inj.tendsto_cofinite.eventually (eventually_cofinite_ne 0)

/-- Finitely many affine functions cannot agree pointwise with a prescribed
affine function on all inputs unless one agrees identically. -/
private theorem avoid (τ : F →+* W) (z : W) (T : Finset ((F →+* W) × W))
    (h : (τ, z) ∉ T) : ∃ a : F, ∀ v ∈ T, v.1 a + v.2 ≠ τ a + z := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert w T _ ih =>
    obtain ⟨a, ha⟩ := ih fun ht => h (Finset.mem_insert_of_mem ht)
    have ex : ∃ b, w.1 b + w.2 ≠ τ b + z := by
      by_contra! he
      have hw : w.2 = z := by simpa using he 0
      have hw' : w.1 = τ := by
        ext b
        exact add_right_cancel (show w.1 b + z = τ b + z by simpa [hw] using he b)
      apply h
      have hwz : w = (τ, z) := Prod.ext hw' hw
      rw [← hwz]
      exact Finset.mem_insert_self ..
    obtain ⟨b, hb⟩ := ex
    suffices ∀ᶠ t : ℚ in cofinite, ∀ v ∈ insert w T,
        v.1 (a + t * (b - a)) + v.2 ≠ τ (a + t * (b - a)) + z by
      obtain ⟨t, ht⟩ := this.exists
      exact ⟨_, ht⟩
    apply (eventually_all_finset _).2
    intro v hv
    have hor : v.1 a + v.2 - (τ a + z) ≠ 0 ∨
        (v.1 b - v.1 a) - (τ b - τ a) ≠ 0 := by
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · by_contra! hzero
        apply hb
        linear_combination hzero.1 + hzero.2
      · exact Or.inl (sub_ne_zero.mpr (ha v hmem))
    filter_upwards [line_ne _ _ hor] with t ht
    simp only [map_add, map_mul, map_ratCast, map_sub]
    intro heq
    apply ht
    linear_combination heq


/-- Restrict one side of a norm quotient to the line a + t. -/
private noncomputable def factors (i : E →+* W) (S : Finset (F →+* E))
    (x : (F →+* E) → E) (a : F) (d : W) : W[X] :=
  ∏ τ ∈ S, (X + C ((i.comp τ) a + i (x τ) - d))

private theorem restrict_line [CharZero E] (i : E →+* W) (S : Finset (F →+* E))
    (x : (F →+* E) → E) (a : F) (t : ℚ) (d : E) :
    (factors i S x a (i d)).eval (t : W) =
      i (∏ τ ∈ S, (τ (a + (t : F)) + x τ - d)) := by
  simp only [factors, eval_prod, eval_add, eval_X, eval_C, RingHom.comp_apply]
  simp only [map_prod, map_add, map_sub, map_ratCast]
  apply Finset.prod_congr rfl
  intro τ _
  ring

/-- A common choice of square root in the comparison field may come from either
embedding of the quadratic field at this place. -/
private theorem transfer [CharZero E] (i : E →+* W) (S : Finset (F →+* E))
    (x : (F →+* E) → E) (a : F) (b : E) (hb : b ^ 2 = -19) (d : W) (hd : d ^ 2 = -19)
    (r s : F → ℚ)
    (h : ∀ᶠ y in cofinite, ∀ c : E, c ^ 2 = -19 →
      (∏ τ ∈ S, (τ y + x τ - c)) =
        ((r y : E) + (s y : E) * c) * ∏ τ ∈ S, (τ y + x τ + c)) :
    ∀ᶠ t : ℚ in cofinite, (factors i S x a d).eval (t : W) =
      ((r (a+t) : W) + (s (a+t) : W) * d) * (factors i S x a (-d)).eval (t : W) := by
  obtain ⟨c, hc, rfl⟩ : ∃ c : E, c ^ 2 = -19 ∧ i c = d := by
    have hsq : (i b) ^ 2 = d ^ 2 := by rw [← map_pow, hb, hd, map_neg, map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with eq | eq
    · exact ⟨b, hb, eq⟩
    · exact ⟨-b, by rw [neg_sq, hb], by rw [map_neg, eq, neg_neg]⟩
  have inj : Function.Injective (fun t : ℚ => a + (t : F)) :=
    fun _ _ ht => Rat.cast_injective (add_left_cancel ht)
  filter_upwards [inj.tendsto_cofinite.eventually h] with t ht
  rw [restrict_line, ← map_neg, restrict_line, ht c hc]
  simp only [sub_neg_eq_add, map_mul, map_add, map_ratCast]

private theorem cross_eq (f g u v : W[X])
    (h : ∀ᶠ t : ℚ in cofinite, f.eval (t : W) * v.eval (t : W) =
      u.eval (t : W) * g.eval (t : W)) : f * v = u * g := by
  have hi := frequently_cofinite_iff_infinite.mp h.frequently
  apply Polynomial.eq_of_infinite_eval_eq
  apply (hi.image (Rat.cast_injective (α := W)).injOn).mono
  rintro _ ⟨t, ht, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_mul]
  exact ht


/-- Match the chosen factor against the second numerator. Shifting by the
nonzero difference of the two roots excludes a match in the first denominator. -/
private theorem match_factor (i : E →+* W) (j : D →+* W)
    (S : Finset (F →+* E)) (T : Finset (F →+* D))
    (x : (F →+* E) → E) (y : (F →+* D) → D)
    (τ : F →+* E) (σ : F →+* D) (hτ : τ ∈ S) (he : i.comp τ = j.comp σ)
    (d : W) (hd : d ≠ 0)
    (h : ∀ a : F, factors i S x a d * factors j T y a (-d) =
        factors j T y a d * factors i S x a (-d)) :
    σ ∈ T ∧ i (x τ) = j (y σ) := by
  classical
  let U := S.image fun ρ => (i.comp ρ, i (x ρ) + d)
  let V := T.image fun ρ => (j.comp ρ, j (y ρ) - d)
  have hm : (i.comp τ, i (x τ) - d) ∈ U ∪ V := by
    by_contra hn
    obtain ⟨a, ha⟩ := avoid _ _ _ hn
    let t := d - ((i.comp τ) a + i (x τ))
    have hval := congrArg (Polynomial.eval t) (h a)
    simp only [eval_mul, factors, eval_prod, eval_add, eval_X, eval_C] at hval
    have hz : (∏ ρ ∈ S, (t + ((i.comp ρ) a + i (x ρ) - d))) = 0 :=
      Finset.prod_eq_zero hτ (by dsimp [t]; ring)
    rw [hz, zero_mul, eq_comm, mul_eq_zero, Finset.prod_eq_zero_iff,
      Finset.prod_eq_zero_iff] at hval
    rcases hval with ⟨ρ, hρ, hzρ⟩ | ⟨ρ, hρ, hzρ⟩
    · apply ha _ (Finset.mem_union_right U (Finset.mem_image_of_mem
        (fun μ => (j.comp μ, j (y μ) - d)) hρ))
      dsimp only [t] at hzρ ⊢
      linear_combination hzρ
    · apply ha _ (Finset.mem_union_left V (Finset.mem_image_of_mem
        (fun μ => (i.comp μ, i (x μ) + d)) hρ))
      dsimp only [t] at hzρ ⊢
      linear_combination hzρ
  rcases Finset.mem_union.mp hm with hU | hV
  · obtain ⟨ρ, _, hρ⟩ := Finset.mem_image.mp hU
    obtain ⟨h1, h2⟩ := Prod.mk.inj hρ
    have : ρ = τ := (RingHom.cancel_left i.injective).mp h1
    subst ρ
    exfalso
    apply hd
    linear_combination h2 / 2
  · obtain ⟨ρ, hmem, hρ⟩ := Finset.mem_image.mp hV
    obtain ⟨h1, h2⟩ := Prod.mk.inj hρ
    have : ρ = σ := (RingHom.cancel_left j.injective).mp (h1.trans he)
    subst ρ
    exact ⟨hmem, (sub_left_inj.mp h2).symm⟩


end SectionConjecture.Interpolation

namespace SectionConjecture
open Interpolation

/-- Simultaneous rationality from the norm identities of §9.2, equation (17).
Here E p is the ambient local field, S p lists the embeddings with finite
coordinate and every other embedding represents infinity. The coefficients r, s
are the rational coordinates of the common value in the basis 1, b of K.
The equality is written with denominators cleared, for both choices of b. -/
public theorem sec9_2_simultaneous_rationality_proof {F : Type} [Field F] [CharZero F]
    {P : Type} (E : P → Type) [∀ p, Field (E p)] [∀ p, CharZero (E p)]
    (b : ∀ p, E p) (hb : ∀ p, b p ^ 2 = -19)
    (S : ∀ p, Finset (F →+* E p)) (x : ∀ p, (F →+* E p) → E p)
    (r s : F → ℚ)
    (h : ∀ p, ∀ᶠ a in Filter.cofinite, ∀ d : E p, d ^ 2 = -19 →
      (∏ τ ∈ S p, (τ a + x p τ - d)) =
        ((r a : E p) + (s a : E p) * d) * ∏ τ ∈ S p, (τ a + x p τ + d)) :
    (∀ p, S p = ∅) ∨
      ∃ ξ : F, ∀ p, ∀ τ : F →+* E p, τ ∈ S p ∧ x p τ = τ ξ := by
  classical
  by_cases hempty : ∀ p, S p = ∅
  · exact Or.inl hempty
  push Not at hempty
  obtain ⟨p, hp⟩ := hempty
  obtain ⟨τ, hτ⟩ := hp
  have compare : ∀ q (σ : F →+* E q) (W : Type) [Field W]
      (i : E p →+* W) (j : E q →+* W), i.comp τ = j.comp σ →
      σ ∈ S q ∧ i (x p τ) = j (x q σ) := by
    intro q σ W _ i j he
    have : CharZero W := charZero_of_injective_ringHom i.injective
    let d := i (b p)
    have hd : d ^ 2 = -19 := by dsimp [d]; rw [← map_pow, hb, map_neg, map_ofNat]
    have hne : d ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow (by decide)] at hd
      norm_num at hd
    apply match_factor i j _ _ _ _ τ σ hτ he d hne
    intro a
    apply cross_eq
    filter_upwards [transfer i (S p) (x p) a (b p) (hb p) d hd r s (h p),
      transfer j (S q) (x q) a (b q) (hb q) d hd r s (h q)] with t ht ht'
    rw [ht, ht', mul_assoc, mul_assoc, mul_comm ((factors i _ _ _ _).eval _)]
  obtain ⟨ξ, hξ⟩ := descend τ (x p τ) (fun W _ i j he => (compare p τ W i j he).2)
  refine Or.inr ⟨ξ, fun q σ => ?_⟩
  obtain ⟨W, _, i, j, he⟩ := amalgamate τ σ
  obtain ⟨hσ, heq⟩ := compare q σ W i j he
  refine ⟨hσ, j.injective ?_⟩
  rw [← heq, ← hξ]
  exact DFunLike.congr_fun he ξ

end SectionConjecture
