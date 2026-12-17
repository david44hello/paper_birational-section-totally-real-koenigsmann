-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SectionConjecture

public theorem fplace_exists_proof (F : Type*) [Field F] : Nonempty (FPlace F F) := by
  let A : ValuationSubring F := ⊤
  refine ⟨⟨A, A.subtype, fun c => ⟨trivial, rfl⟩, ?_⟩⟩
  intro x
  constructor
  · intro hx
    have : x = 0 := Subtype.ext hx
    exact this.symm ▸ Ideal.zero_mem _
  · intro hx
    by_contra hne
    have hu : IsUnit x := .of_mul_eq_one (⟨(x : F)⁻¹, trivial⟩ : A)
      (Subtype.ext (mul_inv_cancel₀ (show (x : F) ≠ 0 from hne)))
    exact hx hu

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private theorem constant_val (P : FPlace F L) (c : F) (hc : c ≠ 0) :
    P.O.valuation (algebraMap F L c) = 1 := by
  obtain ⟨hm, he⟩ := P.fixes c
  rcases P.O.valuation_lt_one_or_eq_one ⟨_, hm⟩ with h | h
  · exact (hc (he.symm.trans ((P.ker_eq _).mpr ((P.O.valuation_lt_one_iff _).mpr h)))).elim
  · exact h

public theorem thmC_divisible_proof {F L : Type*} [Field F] [Field L] [Algebra F L] (P : FPlace F L) (n : ℕ)
    (hK : ∀ y : L, y ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∃ w : L, y = algebraMap F L c * w ^ n) :
    ∀ y : L, y ≠ 0 → ∃ w : L, P.O.valuation y = P.O.valuation w ^ n := by
  intro y hy
  obtain ⟨c, hc, w, rfl⟩ := hK y hy
  exact ⟨w, by rw [map_mul, map_pow, constant_val P c hc, one_mul]⟩

/-- Affine change of a finite input, keeping track of its residue. -/
private theorem affine_res (P : FPlace F L) {x : L} (hx : x ∈ P.O) (m k : F) :
    ∃ h : algebraMap F L m * x + algebraMap F L k ∈ P.O,
      P.res ⟨_, h⟩ = m * P.res ⟨x, hx⟩ + k := by
  obtain ⟨hm, em⟩ := P.fixes m
  obtain ⟨hk, ek⟩ := P.fixes k
  refine ⟨add_mem (mul_mem hm hx) hk, ?_⟩
  change P.res ((⟨_, hm⟩ : P.O) * ⟨x, hx⟩ + ⟨_, hk⟩) = _
  rw [map_add, map_mul, em, ek]

private theorem square_res (P : FPlace F L) (c : F) (hc : c ≠ 0) (w : L)
    {y : L} (hy : y ∈ P.O) (ey : y = algebraMap F L c * w ^ 2) :
    ∃ u : F, P.res ⟨_, hy⟩ = c * u ^ 2 := by
  subst y
  have hv := (P.O.valuation_le_one_iff _).mpr hy
  rw [map_mul, constant_val P c hc, one_mul, map_pow] at hv
  have hw := P.O.mem_of_valuation_le_one w
    ((pow_le_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hv)
  obtain ⟨hm, em⟩ := P.fixes c
  refine ⟨P.res ⟨w, hw⟩, ?_⟩
  change P.res ((⟨_, hm⟩ : P.O) * (⟨_, hw⟩ : P.O) ^ 2) = _
  rw [map_mul, map_pow, em]

/-- Two distinct finite residues can be moved to one and a nonsquare. -/
private theorem same_res
    (hsq : ∀ y : L, y ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∃ w : L, y = algebraMap F L c * w ^ 2)
    (hns : ∃ d : F, ¬ IsSquare d) (P Q : FPlace F L) {x : L}
    (hp : x ∈ P.O) (hq : x ∈ Q.O) : P.res ⟨_, hp⟩ = Q.res ⟨_, hq⟩ := by
  by_contra h
  obtain ⟨d, hd⟩ := hns
  let a := P.res ⟨x, hp⟩
  let b := Q.res ⟨x, hq⟩
  let m := (d - 1) / (b - a)
  let k := 1 - m * a
  have h₁ : m * a + k = 1 := by dsimp [k]; ring
  have h₂ : m * b + k = d := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    dsimp [k, m]
    field_simp
    ring
  obtain ⟨hy, ep⟩ := affine_res P hp m k
  obtain ⟨hy', eq⟩ := affine_res Q hq m k
  have hy0 : algebraMap F L m * x + algebraMap F L k ≠ 0 := by
    intro ey
    have hz : (⟨_, hy⟩ : P.O) = 0 := Subtype.ext ey
    exact zero_ne_one ((P.res.map_zero).symm.trans ((congrArg P.res hz.symm).trans (ep.trans h₁)))
  obtain ⟨c, hc, w, ew⟩ := hsq _ hy0
  have hpw : ∃ u : F, 1 = c * u ^ 2 := by
    rw [← ep.trans h₁]
    exact square_res P c hc w hy ew
  have hqw : ∃ v : F, d = c * v ^ 2 := by
    rw [← eq.trans h₂]
    exact square_res Q c hc w hy' ew
  obtain ⟨u, hu⟩ := hpw
  obtain ⟨v, hv⟩ := hqw
  have hu0 : u ≠ 0 := by intro e; simp [e] at hu
  apply hd
  refine ⟨v / u, ?_⟩
  rw [hv, div_mul_div_comm, eq_div_iff (mul_ne_zero hu0 hu0)]
  calc
    c * v ^ 2 * (u * u) = v * v * (c * u ^ 2) := by ring
    _ = v * v := by rw [← hu, mul_one]

/-- If an element is finite at P only, a constant shift and inversion give
an element finite at both places with different residues. -/
private theorem same_domain
    (hsq : ∀ y : L, y ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∃ w : L, y = algebraMap F L c * w ^ 2)
    (hns : ∃ d : F, ¬ IsSquare d) (P Q : FPlace F L) {x : L}
    (hp : x ∈ P.O) : x ∈ Q.O := by
  by_contra hq
  let k := 1 - P.res ⟨x, hp⟩
  let y := x + algebraMap F L k
  obtain ⟨hpk, hpk'⟩ := P.fixes k
  have hy : y ∈ P.O := add_mem hp hpk
  have hres : P.res ⟨_, hy⟩ = 1 := by
    change P.res ((⟨_, hp⟩ : P.O) + ⟨_, hpk⟩) = 1
    rw [map_add, hpk']
    dsimp [k]
    ring
  have hn : y ∉ Q.O := by
    intro h
    apply hq
    simpa [y] using Q.O.sub_mem h (Q.fixes k).choose
  have hqinv := (Q.O.mem_or_inv_mem y).resolve_left hn
  have hpinv : y⁻¹ ∈ P.O := by
    have hv : P.O.valuation y = 1 := by
      rcases P.O.valuation_lt_one_or_eq_one ⟨_, hy⟩ with lt | eq
      · exact (one_ne_zero (hres.symm.trans
          ((P.ker_eq _).mpr ((P.O.valuation_lt_one_iff _).mpr lt)))).elim
      · exact eq
    rw [← P.O.valuation_le_one_iff, map_inv₀, hv, inv_one]
  have hzero : Q.res ⟨_, hqinv⟩ = 0 :=
    (Q.ker_eq _).mpr ((Q.O.coe_mem_nonunits_iff).mp
      ((Q.O.inv_mem_nonunits_iff).mpr (Or.inr hn)))
  have hz := (same_res hsq hns P Q hpinv hqinv).trans hzero
  have hy0 : y ≠ 0 := fun e => hn (e.symm ▸ Q.O.zero_mem)
  have hm : (⟨_, hy⟩ : P.O) * ⟨_, hpinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hy0)
  have he := congrArg P.res hm
  rw [map_mul, hz, mul_zero, map_one] at he
  exact zero_ne_one he

public theorem thmC_uniqueness_proof {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hsq : ∀ y : L, y ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∃ w : L, y = algebraMap F L c * w ^ 2)
    (hns : ∃ d : F, ¬ IsSquare d) (P₁ P₂ : FPlace F L) : P₁.value = P₂.value := by
  funext x
  by_cases h : x ∈ P₁.O
  · have h' := same_domain hsq hns P₁ P₂ h
    simp only [FPlace.value, dite_eq_left h, dite_eq_left h', same_res hsq hns P₁ P₂ h h']
  · have h' : x ∉ P₂.O := fun hx => h (same_domain hsq hns P₂ P₁ hx)
    simp only [FPlace.value, dite_eq_right h, dite_eq_right h']

end SectionConjecture
