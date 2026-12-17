-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Elementary steps

Proofs of the order computation in Lemma 2.1, the quaternion identities and the residue and
interpolation arithmetic of §3, the substitution of §4.3, the Frobenius inversion of §5.2, the
class number inputs of §9.1, and the absence of ramification in the proof of Theorem B.
-/

@[expose] public section

namespace SectionConjecture

theorem lemma_2_1_order_proof (p m : ℕ) (hp : p.Prime) (hm : 2 ≤ m) :
    orderOf (p : ZMod (p ^ m - 1)) = m := by
  have hp2 := hp.two_le
  have hpos : ∀ j, 1 ≤ p ^ j := fun j => Nat.one_le_pow _ _ (by omega)
  rw [orderOf_eq_iff (by omega)]
  constructor
  · rw [← Nat.cast_pow]
    have h : p ^ m = (p ^ m - 1) + 1 := by have := hpos m; omega
    rw [h, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  · intro j hjm hj0 h
    rw [← Nat.cast_pow] at h
    have h' : p ^ j % (p ^ m - 1) = 1 % (p ^ m - 1) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by rw [Nat.cast_one]; exact h)
    have hlt : p ^ j < p ^ m := Nat.pow_lt_pow_right (by omega) hjm
    have hgt : 1 < p ^ j := Nat.one_lt_pow (by omega) (by omega)
    have hN : 1 < p ^ m - 1 := by omega
    rw [Nat.mod_eq_of_lt hN] at h'
    rcases (show p ^ j < p ^ m - 1 ∨ p ^ j = p ^ m - 1 by omega) with hj | hj
    · rw [Nat.mod_eq_of_lt hj] at h'
      omega
    · rw [hj, Nat.mod_self] at h'
      omega

theorem lemma_3_1_quaternion_proof :
    quatI * quatI = 2 ∧ quatJB * quatJB = -3 ∧ quatI * quatJB = -(quatJB * quatI) ∧
      quatMu * quatI = -(quatI * quatMu) ∧ star quatI * quatMu = quatMu * quatI ∧
      quatMu * quatMu = -6 ∧ (2 - quatI) * quatMu = 2 * quatJB ∧
      (2 + quatI) * quatMu = 2 * (3 * quatJB + 2 * (quatI * quatJB)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [quatI, quatJB, quatMu, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;> norm_num

theorem sec3_1_residue_arithmetic_proof :
    SqClassEq ((-2 * (27 * 0 + 16) : ℚ)⁻¹) (-2) ∧ SqClassEq (-(-2 * 27) / (-6) : ℚ) (-1) ∧
      SqClassEq (-6 * (-16 / 27) : ℚ) 2 ∧ SqClassEq (2 * (-1) : ℚ) (-2) ∧
      SqClassEq (-2 * (-6) * (-3) : ℚ) (-1) := by
  refine ⟨⟨1 / 8, by norm_num, by norm_num⟩, ⟨3, by norm_num, by norm_num⟩,
    ⟨4 / 3, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
    ⟨6, by norm_num, by norm_num⟩⟩

theorem sec3_2_norm_identity_proof {k : Type*} [Field k] [CharZero k] (a y : k) (ha : a ≠ 0) :
    interpZ a y ^ 2 - 2 * y ^ 2 = interpT a y ^ 2 + 16 := by
  have h2a : (2 : k) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  simp only [interpZ, interpT]
  field_simp
  ring

theorem sec3_2_obstruction_proof {k : Type*} [Field k] [CharZero k] (t r : k) (hr : r ^ 2 = 2) :
    -6 * interpJ t = 2 * (t ^ 2 + 16) / 9 ∧ -2 * (27 * interpJ t + 16) = 2 * t ^ 2 ∧
      (2 + r) * (2 - r) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [interpJ]; ring
  · simp only [interpJ]; ring
  · linear_combination (-1 : k) * hr

theorem sec4_3_substitution_proof {k : Type*} [Field k] (b α c : k) (hb : b ^ 2 = -19) :
    hSubst α c b = b ∧ hSubst α c (-b) = -b ∧
      ∀ y : k, y ^ 2 + 19 ≠ 0 → 1 + c * (y ^ 2 + 19) ≠ 0 →
        (y ^ 2 + 19) / (1 + c * (y ^ 2 + 19)) ≠ 0 ∧
          ∀ α₁ α₂ : k, hSubst α₁ c y - hSubst α₂ c y =
            (α₁ - α₂) * ((y ^ 2 + 19) / (1 + c * (y ^ 2 + 19))) := by
  have h0 : b ^ 2 + 19 = 0 := by rw [hb]; ring
  have h0' : (-b) ^ 2 + 19 = 0 := by rw [neg_sq, hb]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [hSubst, h0, mul_zero, add_zero, div_one]
  · simp only [hSubst, h0', mul_zero, add_zero, div_one]
  · intro y hy hd
    refine ⟨div_ne_zero hy hd, fun α₁ α₂ => ?_⟩
    simp only [hSubst]
    field_simp
    ring

theorem sec5_2_frobenius_inverts_proof {G : Type*} [Group G] (ζ : G) (hζ : orderOf ζ = 3)
    (q : ℕ) (hq : q % 3 = 2) : ζ ^ q = ζ⁻¹ ∧ ζ ^ q ≠ ζ := by
  have h3 : ζ ^ 3 = 1 := by rw [← hζ]; exact pow_orderOf_eq_one ζ
  have hq' : ζ ^ q = ζ ^ 2 := by
    rw [← Nat.div_add_mod q 3, hq, pow_add, pow_mul, h3, one_pow, one_mul]
  have h2 : ζ ^ 2 = ζ⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, h3]
  refine ⟨hq'.trans h2, ?_⟩
  rw [hq']
  intro h
  have h1 : ζ = 1 := by
    have : ζ * ζ = ζ * 1 := by rw [mul_one, ← sq, h]
    exact mul_left_cancel this
  rw [h1, orderOf_one] at hζ
  omega

theorem sec9_1_minkowski_bound_proof : 2 / Real.pi * Real.sqrt 19 < 3 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hs : Real.sqrt 19 < 9 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
  linarith

theorem sec9_1_two_inert_proof : ∀ x : ZMod 2, x ^ 2 - x + 5 ≠ 0 := by
  decide

theorem thmB_no_ramification_proof {Γ : Type*} [AddCommGroup Γ] (Δ : AddSubgroup Γ)
    (htf : ∀ (n : ℕ) (g : Γ), n ≠ 0 → n • g = 0 → g = 0)
    (hdiv : ∀ h ∈ Δ, ∀ n : ℕ, n ≠ 0 → ∃ h' ∈ Δ, n • h' = h)
    (hfin : ∀ g : Γ, ∃ n : ℕ, n ≠ 0 ∧ n • g ∈ Δ) : Δ = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨n, hn, hg⟩ := hfin g
  obtain ⟨h', hh', hnh⟩ := hdiv _ hg n hn
  have hgh : g = h' := sub_eq_zero.mp (htf n (g - h') hn (by rw [smul_sub, hnh, sub_self]))
  rw [hgh]
  exact hh'

end SectionConjecture
