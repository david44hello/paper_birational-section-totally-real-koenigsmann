-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.FieldSimp

open IntermediateField Module
namespace SectionConjecture.Henselianity
/-!
# Henselianity of a rational place

Prolong the valuation to the algebraic closure. In a basis of the algebraic
constants over the ground field, an integral vector has integral coefficients:
scaling by a largest coefficient and reducing proves this by linear independence.
Thus every automorphism fixing the extension field preserves the valuation ring.
A simple root over the residue field then lifts uniquely upstairs and is fixed,
so descends by infinite Galois theory.
-/
section PowerClasses

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    [Algebra F L] [Algebra (AlgebraicClosure F) (AlgebraicClosure L)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L)]

local notation "Ω" => AlgebraicClosure L
local notation "A" => AlgebraicClosure F
local notation "ι" => algebraMap A Ω
local notation "j" => algebraMap L Ω
local notation "res" => (MonoidHom.comp (AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) A)
  (AlgEquiv.restrictScalarsHom (S := L) F))

omit [CharZero L] in
private theorem res_compat (g : Gal(Ω/L)) (c : A) :
    ι (res g c) = g (ι c) :=
  (AlgEquiv.restrictScalarsHom F g).restrictNormal_commutes A c

/-- Injectivity of restriction implies that the algebraic closure of L
is generated over L by the constants, even as a vector space. -/
private theorem constants_span (hinj : Function.Injective res) :
    ⊤ ≤ Submodule.span L (Set.range ι) := by
  let S : Set Ω := Set.range ι
  have hs : adjoin L S = ⊤ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin L S)]
    apply top_unique
    intro y _
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    have hg1 : res g = res 1 := by
      rw [map_one]
      apply AlgEquiv.ext
      intro c
      apply (ι).injective
      rw [res_compat]
      exact (mem_fixingSubgroup_iff _ g).mp hg _ (subset_adjoin L S ⟨c, rfl⟩)
    have hg2 : g = 1 := hinj hg1
    rw [hg2]
    rfl
  have ht : Algebra.adjoin L S = ⊤ := by
    rw [← adjoin_toSubalgebra, hs]
    rfl
  have hc : (↑(Submonoid.closure S) : Set Ω) = S :=
    congrArg (fun M : Submonoid Ω => (M : Set Ω)) (Submonoid.closure_eq (ι).range.toSubmonoid)
  have hh := Algebra.adjoin_eq_span L S
  rw [ht, hc] at hh
  exact hh.le

variable (P : FPlace F L) (W : ValuationSubring (AlgebraicClosure L))
  (hO : ∀ a : P.O, algebraMap L (AlgebraicClosure L) (a : L) ∈ W)
  (hN : ∀ a : P.O, P.res a = 0 → algebraMap L (AlgebraicClosure L) (a : L) ∈ W.nonunits)

include hO in
omit [CharZero F] [CharZero L] in
private theorem const_mem (c : A) : ι c ∈ W := by
  have : Valuation.IsTrivialOn F W.valuation := by
    constructor
    intro a ha
    rw [IsScalarTower.algebraMap_apply F L Ω]
    let z := algebraMap F L a
    have hz : j z ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr ha)
    apply le_antisymm
    · exact (W.valuation_le_one_iff _).mpr (hO ⟨_, (P.fixes a).choose⟩)
    · rw [Valuation.one_le_val_iff _ hz, ← map_inv₀, ← map_inv₀]
      exact (W.valuation_le_one_iff _).mpr (hO ⟨_, (P.fixes a⁻¹).choose⟩)
  by_cases hc : c = 0
  · simp [hc]
  rw [← W.valuation_le_one_iff]
  apply le_of_eq
  by_contra he
  have ht := Valuation.transcendental_of_ne_one F (v := W.valuation) (ι c)
    ((map_ne_zero _).mpr hc) he
  exact ht ((Algebra.IsAlgebraic.isAlgebraic (R := F) c).algebraMap)

omit [CharZero L] in
private theorem small_mul {x y : Ω} (hx : x ∈ W.nonunits) (hy : y ∈ W) :
    x * y ∈ W.nonunits := by
  rw [W.mem_nonunits_iff, map_mul]
  exact (mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr hy)).trans_lt hx

include hN in
omit [CharZero F] in
private theorem residue_diff (a : P.O) : j (a : L) - ι (algebraMap F A (P.res a)) ∈ W.nonunits := by
  obtain ⟨hm, he⟩ := P.fixes (P.res a)
  have hh := hN (a - ⟨_, hm⟩) (by rw [map_sub, he, sub_self])
  rw [← IsScalarTower.algebraMap_apply F A Ω, IsScalarTower.algebraMap_apply F L Ω, ← map_sub]
  exact hh

include hO hN in
private theorem residue_indep {I : Type*} (B : Basis I F A) (T : Finset I)
    (a : I → P.O) (ht : (∑ i ∈ T, j (a i : L) * ι (B i)) ∈ W.nonunits) :
    ∀ i ∈ T, P.res (a i) = 0 := by
  have hd : (∑ i ∈ T, (j (a i : L) - ι (algebraMap F A (P.res (a i)))) * ι (B i))
      ∈ W.nonunits := by
    exact sum_mem fun i _ => small_mul W (residue_diff P W hN _) (const_mem P W hO _)
  let z := ∑ i ∈ T, P.res (a i) • B i
  have hz : ι z ∈ W.nonunits := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← map_mul, ← Algebra.smul_def, ← map_sum] at hd
    simp only [← Algebra.smul_def] at ht
    have hsub := sub_mem ht hd
    rw [sub_sub_cancel] at hsub
    exact hsub
  have he : z = 0 := by
    rcases (W.mem_nonunits_iff_or).mp hz with e | e
    · exact (map_eq_zero _).mp e
    · rw [← map_inv₀] at e
      exact (e (const_mem P W hO z⁻¹)).elim
  exact linearIndependent_iff'.mp B.linearIndependent T (fun i => P.res (a i)) he

include hO hN in
private theorem normalized {I : Type*} (B : Basis I F A) (T : Finset I)
    (a : I → L) (ht : (∑ i ∈ T, j (a i) * ι (B i)) ∈ W) :
    ∀ i ∈ T, a i ∈ P.O := by
  classical
  intro i hi
  by_contra he
  obtain ⟨k, hk, hm⟩ := T.exists_max_image (fun l => P.O.valuation (a l)) ⟨i, hi⟩
  have hn : a k ∉ P.O := fun h => he (P.O.mem_of_valuation_le_one _ ((hm _ hi).trans
    ((P.O.valuation_le_one_iff _).mpr h)))
  have hn0 : a k ≠ 0 := fun h => hn (h.symm ▸ P.O.zero_mem)
  have hk' : (a k)⁻¹ ∈ P.O.nonunits := (P.O.inv_mem_nonunits_iff).mpr (Or.inr hn)
  have hsmall := hN ⟨_, ValuationSubring.nonunits_subset hk'⟩
    ((P.ker_eq _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hk'))
  have hm' (l : I) (hl : l ∈ T) : (a k)⁻¹ * a l ∈ P.O := by
    rw [← P.O.valuation_le_one_iff, map_mul, map_inv₀,
      inv_mul_le_iff₀ (show 0 < P.O.valuation (a k) from
        lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero _).mpr hn0))), mul_one]
    exact hm _ hl
  let q : I → P.O := fun l => if hl : l ∈ T then ⟨_, hm' l hl⟩ else 0
  have hq : (∑ l ∈ T, j (q l : L) * ι (B l)) ∈ W.nonunits := by
    convert small_mul W hsmall ht using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    simp [q, hl, mul_assoc]
  have hqk : q k = 1 := Subtype.ext (by simp [q, hk, hn0])
  have e := residue_indep P W hO hN B T q hq k hk
  rw [hqk, map_one] at e
  exact one_ne_zero e


include hO hN in
private theorem invariant (hinj : Function.Injective res) (g : Gal(Ω/L)) {x : Ω}
    (hx : x ∈ W) : g x ∈ W := by
  classical
  let B := Module.Free.chooseBasis F A
  have hspan : x ∈ Submodule.span L (Set.range (fun i => ι (B i))) := by
    refine (show Submodule.span L (Set.range ι) ≤ _ from ?_) (constants_span hinj trivial)
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    have hc : c ∈ Submodule.span F (Set.range B) := by rw [B.span_eq]; trivial
    induction hc using Submodule.span_induction with
    | mem a h => obtain ⟨i, rfl⟩ := h; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul d a _ ha =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply F L Ω, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ha
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  simp only [Finsupp.sum, Algebra.smul_def] at hc
  rw [← hc] at hx ⊢
  have hm := normalized P W hO hN B c.support c hx
  rw [map_sum]
  apply sum_mem
  intro i hi
  rw [map_mul, g.commutes, ← res_compat]
  exact mul_mem (hO ⟨_, hm i hi⟩) (const_mem P W hO _)

include hN in
omit [CharZero F] [CharZero L] [Algebra A Ω] [IsScalarTower F A Ω] in
private theorem contracts (y : L) (hy : j y ∈ W) : y ∈ P.O := by
  by_contra hn
  have hnu := (P.O.inv_mem_nonunits_iff).mpr (Or.inr hn)
  have hw : j y⁻¹ ∈ W.nonunits := hN ⟨_, ValuationSubring.nonunits_subset hnu⟩
    ((P.ker_eq _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hnu))
  rw [map_inv₀, W.inv_mem_nonunits_iff] at hw
  exact hn ((map_eq_zero _).mp (hw.resolve_right (not_not.mpr hy)) ▸ P.O.zero_mem)

end PowerClasses

open Polynomial IsLocalRing

private theorem simple_lift {D : Type*} [CommRing D] [IsDomain D] [IsLocalRing D]
    (p : D[X]) (hm : p.Monic) (hs : p.Splits) (a : D)
    (ha : p.eval a ∈ maximalIdeal D) (hu : IsUnit (p.derivative.eval a)) :
    ∃! z, p.IsRoot z ∧ z - a ∈ maximalIdeal D := by
  let φ := residue D
  have em (x : D) : φ x = 0 ↔ x ∈ maximalIdeal D := by
    rw [← ker_residue]; rfl
  have he := (em _).mpr ha
  rw [hs.eval_eq_prod_roots_of_monic hm, map_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.mem_map] at he
  obtain ⟨u, hu', he'⟩ := he
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hu'
  have hroot := (mem_roots hm.ne_zero).mp hz
  have hea : φ z = φ a := (sub_eq_zero.mp ((map_sub φ a z).symm.trans he')).symm
  refine ⟨z, ⟨hroot, (em _).mp (by rw [map_sub, hea, sub_self])⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  have hwa := (em _).mpr hw'
  rw [map_sub, sub_eq_zero] at hwa
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hqa : φ (q.eval a) ≠ 0 := by
    have hdu := (hu.map φ).ne_zero
    rw [hq, derivative_mul] at hdu
    simpa only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, map_add, map_mul, map_sub, hea, sub_self,
      zero_mul, add_zero] using hdu
  have hqw : q.eval w ≠ 0 := by
    intro e
    apply hqa
    obtain ⟨t, ht⟩ := sub_dvd_eval_sub a w q
    rw [e, sub_zero] at ht
    rw [ht, map_mul, map_sub, hwa, sub_self, zero_mul]
  rw [IsRoot.def, hq, eval_mul, eval_sub, eval_X, eval_C] at hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right hqw)

private theorem split_in_ring {E : Type*} [Field E] [IsAlgClosed E] (V : ValuationSubring E)
    (p : V[X]) (hm : p.Monic) : p.Splits := by
  apply Splits.of_splits_map_of_injective (i := algebraMap V E)
    (IsFractionRing.injective V E) (IsAlgClosed.splits _)
  intro x hx
  apply IsIntegrallyClosedIn.algebraMap_eq_of_integral
  exact ⟨p, hm, by rw [← eval_map]; exact (mem_roots (hm.map _).ne_zero).mp hx⟩


/-- Descent of a simple lift fixed by the automorphisms of a local extension. -/
private theorem descend_lift {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [IsLocalRing R] [IsLocalRing S] (i : R →+* S) [IsLocalHom i]
    (hi : Function.Injective i) (hs : ∀ p : S[X], p.Monic → p.Splits)
    (hfix : ∀ z, (∀ g : S →+* S, Function.Surjective g → g.comp i = i → g z = z) →
      ∃ y, i y = z) : HenselianLocalRing R := by
  constructor
  intro p hp a ha hu
  have h₁ : (p.map i).eval (i a) ∈ maximalIdeal S := by
    rw [eval_map, eval₂_at_apply]
    exact map_nonunit i _ ha
  have h₂ : IsUnit ((p.map i).derivative.eval (i a)) := by
    rw [derivative_map, eval_map, eval₂_at_apply]
    exact hu.map i
  obtain ⟨z, ⟨hz, hz'⟩, uniq⟩ := simple_lift (p.map i) (hp.map _) (hs _ (hp.map _)) _ h₁ h₂
  have hf : ∀ g : S →+* S, Function.Surjective g → g.comp i = i → g z = z := by
    intro g hg eg
    have : IsLocalHom g := IsLocalHom.of_surjective _ hg
    apply uniq
    constructor
    · rw [IsRoot.def, eval_map] at hz ⊢
      have h := congrArg g hz
      rw [hom_eval₂, eg, map_zero] at h
      exact h
    · have h := map_nonunit g _ hz'
      rw [map_sub, show g (i a) = i a from DFunLike.congr_fun eg a] at h
      exact h
  obtain ⟨y, rfl⟩ := hfix z hf
  refine ⟨y, ?_, ?_⟩
  · rw [IsRoot.def, eval_map, eval₂_at_apply] at hz
    exact hi (hz.trans (map_zero i).symm)
  · intro hunit
    exact hz' (by rw [← map_sub]; exact IsUnit.map i hunit)

end SectionConjecture.Henselianity

namespace SectionConjecture

open Henselianity IsLocalRing

/-- Henselianity of a supplied place under injectivity of restriction. -/
public theorem thmC_henselian_of_restriction_proof {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    [Algebra F L] [Algebra (AlgebraicClosure F) (AlgebraicClosure L)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L)]
    (hinj : Function.Injective (Field.absoluteGaloisGroup.mapOfAlgebra F L))
    (P : FPlace F L) : HenselianLocalRing P.O := by
  let J := algebraMap L (AlgebraicClosure L)
  let e := J.comp P.O.subtype
  obtain ⟨W, hO, hi⟩ := IsLocalRing.exists_factor_valuationRing e
  let i : P.O →+* W := e.codRestrict W.toSubring hO
  have il : IsLocalHom i := hi
  have hN : ∀ a : P.O, P.res a = 0 → J (a : L) ∈ W.nonunits := by
    intro a ha
    exact (ValuationSubring.coe_mem_nonunits_iff (a := i a)).mpr
      (map_nonunit i _ ((P.ker_eq _).mp ha))
  have iinj : Function.Injective i := fun a b he =>
    Subtype.ext (J.injective (congrArg (fun t : W => (t : AlgebraicClosure L)) he))
  apply descend_lift i iinj (split_in_ring W)
  intro z hz
  let σ (g : Gal(AlgebraicClosure L/L)) : W →+* W :=
    (g.toRingEquiv.toRingHom.comp W.subtype).codRestrict W.toSubring
      (fun x => invariant P W hO hN hinj g x.2)
  have hfixed : (z : AlgebraicClosure L) ∈ Set.range J := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    have surj : Function.Surjective (σ g) := by
      intro x
      exact ⟨σ g.symm x, Subtype.ext (g.apply_symm_apply _)⟩
    have eg : (σ g).comp i = i := RingHom.ext fun x => Subtype.ext (g.commutes (x : L))
    exact congrArg (fun t : W => (t : AlgebraicClosure L)) (hz _ surj eg)
  obtain ⟨y, hy⟩ := hfixed
  have hym : J y ∈ W := hy.symm ▸ z.2
  exact ⟨⟨y, contracts P W hN y hym⟩, Subtype.ext hy⟩

end SectionConjecture
