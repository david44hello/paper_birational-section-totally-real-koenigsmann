-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Proofs.Places
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

open IntermediateField Module
namespace SectionConjecture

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

/-- Switch the roles of the two coefficient fields in a sum of products. -/
private theorem flip_span {B C D : Type*} [Field B] [Field C] [Field D]
    [Algebra B D] [Algebra C D]
    (h : ⊤ ≤ Submodule.span B (Set.range (algebraMap C D))) :
    ⊤ ≤ Submodule.span C (Set.range (algebraMap B D)) := by
  intro z hz
  let T := Submodule.span C (Set.range (algebraMap B D))
  suffices ∀ r : B, algebraMap B D r * z ∈ T by simpa using this 1
  have hz' := h hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    intro r
    rw [mul_comm, ← Algebra.smul_def]
    exact T.smul_mem c (Submodule.subset_span ⟨r, rfl⟩)
  | zero => simp
  | add x y _ _ ihx ihy =>
    intro r
    rw [mul_add]
    exact T.add_mem (ihx r) (ihy r)
  | smul b x _ ih =>
    intro r
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
    exact ih (r * b)

/-- The coefficient map for a basis fixed by the automorphism is equivariant. -/
private theorem equivariant_coord {I : Type*} (B : Basis I A Ω)
    (hB : Set.range B ⊆ Set.range j) (g : Gal(Ω/L)) (i : I) (x : Ω) :
    B.coord i (g x) = res g (B.coord i x) := by
  classical
  have hx : x ∈ Submodule.span A (Set.range B) := by rw [B.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl⟩ := hB hx
    have hg : g x = x := by rw [← hl, g.commutes]
    obtain ⟨k, rfl⟩ := hx
    rw [hg, Basis.coord_apply, Basis.repr_self_apply]
    split <;> simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x _ hx =>
    have hg : g (a • x) = res g a • g x := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, res_compat]
    rw [hg, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, hx]

omit [CharZero F] [CharZero L] [Algebra F L] [IsScalarTower F A Ω] in
private theorem multiplier (g : Gal(Ω/L)) (x : Ω) (hx : x ≠ 0)
    (n : ℕ) (hn : 0 < n) (h : g (x ^ n) = x ^ n) :
    ∃ a : A, a ^ n = 1 ∧ g x = a • x := by
  have he : (g x / x) ^ n = 1 := by rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ hx)]
  have hm : g x / x ∈ algebraicClosure A Ω :=
    mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hn (by rw [he]; exact isAlgebraic_one))
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff A Ω).mpr inferInstance, mem_bot] at hm
  obtain ⟨a, ha⟩ := hm
  refine ⟨a, (ι).injective ?_, ?_⟩
  · rw [map_pow, map_one, ha, he]
  · rw [Algebra.smul_def, ha, div_mul_cancel₀ _ hx]


/-- A nonzero coordinate of an n-th root transforms with the same multiplier.
The coordinate's n-th power and the normalized vector then descend separately. -/
private theorem factor_power (hres : Function.Bijective res) (n : ℕ) (hn : 0 < n)
    (y : L) (hy : y ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ w : L, y = algebraMap F L c * w ^ n := by
  classical
  have hspan := flip_span (B := L) (C := A) (constants_span hres.1)
  let B := Basis.ofSpan hspan
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (j y) hn
  have hx0 : x ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at hx
    exact ((map_ne_zero j).mpr hy) hx.symm
  obtain ⟨i, hi⟩ : ∃ i, B.coord i x ≠ 0 := by
    by_contra! hzero
    apply hx0
    apply B.repr.injective
    ext i
    rw [map_zero]
    exact hzero i
  let u := B.coord i x
  have hu : u ≠ 0 := hi
  have hg (g : Gal(Ω/L)) : ∃ a : A, a ^ n = 1 ∧ g x = a • x ∧ res g u = a * u := by
    obtain ⟨a, ha, hax⟩ := multiplier (F := F) g x hx0 n hn (by rw [hx, g.commutes])
    refine ⟨a, ha, hax, ?_⟩
    rw [show u = B.coord i x from rfl, ← equivariant_coord B (Basis.ofSpan_subset hspan),
      hax, map_smul, smul_eq_mul]
  obtain ⟨c, hc⟩ : u ^ n ∈ Set.range (algebraMap F A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨g, rfl⟩ := hres.2 σ
    obtain ⟨a, ha, _, hau⟩ := hg g
    rw [map_pow, hau, mul_pow, ha, one_mul]
  obtain ⟨w, hw⟩ : x / ι u ∈ Set.range j := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    obtain ⟨a, ha, hax, hau⟩ := hg g
    have ha0 : a ≠ 0 := by intro he; rw [he, zero_pow hn.ne'] at ha; exact zero_ne_one ha
    rw [map_div₀, hax, Algebra.smul_def, ← res_compat, hau, map_mul,
      mul_div_mul_left _ _ ((map_ne_zero ι).mpr ha0)]
  refine ⟨c, ?_, w, (j).injective ?_⟩
  · intro he
    rw [he, map_zero] at hc
    exact (pow_ne_zero n hu) hc.symm
  · rw [map_mul, map_pow, hw, ← hx, ← IsScalarTower.algebraMap_apply F L Ω,
      IsScalarTower.algebraMap_apply F A Ω, hc, map_pow, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero n ((map_ne_zero ι).mpr hu))]

end PowerClasses

/-- Power-class surjectivity from the isomorphism on absolute Galois groups. -/
public theorem thmC_power_classes_proof {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    [Algebra F L] [Algebra (AlgebraicClosure F) (AlgebraicClosure L)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L)]
    (hres : Function.Bijective (Field.absoluteGaloisGroup.mapOfAlgebra F L))
    (n : ℕ) (hn : 0 < n) :
    ∀ y : L, y ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∃ w : L, y = algebraMap F L c * w ^ n := by
  exact factor_power (F := F) (L := L) ⟨hres.1, hres.2⟩ n hn

public theorem thmC_divisible_of_restriction_proof {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    [Algebra F L] [Algebra (AlgebraicClosure F) (AlgebraicClosure L)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L)]
    (hres : Function.Bijective (Field.absoluteGaloisGroup.mapOfAlgebra F L))
    (P : FPlace F L) (n : ℕ) (hn : 0 < n) :
    ∀ y : L, y ≠ 0 → ∃ w : L, P.O.valuation y = P.O.valuation w ^ n := by
  exact thmC_divisible_proof P n (thmC_power_classes_proof hres n hn)

public theorem thmC_uniqueness_of_restriction_proof {F L : Type*} [Field F] [Field L]
    [NumberField F] [NumberField.IsTotallyReal F] [CharZero L]
    [Algebra F L] [Algebra (AlgebraicClosure F) (AlgebraicClosure L)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L)]
    (hres : Function.Bijective (Field.absoluteGaloisGroup.mapOfAlgebra F L))
    (P₁ P₂ : FPlace F L) : P₁.value = P₂.value := by
  have hns : ¬ IsSquare (-1 : F) := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    let f := NumberField.InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
    rintro ⟨d, hd⟩
    have e := congrArg f hd
    rw [map_neg, map_one, map_mul] at e
    linarith [sq_nonneg (f d)]
  exact thmC_uniqueness_proof (thmC_power_classes_proof hres 2 (by decide)) ⟨-1, hns⟩ P₁ P₂

end SectionConjecture
