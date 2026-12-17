-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic.Linarith

open Filter NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace SectionConjecture

variable {K : Type} [Field K] [NumberField K]

open NumberField.InfinitePlace

private theorem finite_units (hK : Module.finrank ℚ K = 2) (b : K) (hb : b ^ 2 = -19) :
    Finite (𝓞 K)ˣ := by
  classical
  have hre : nrRealPlaces K = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    constructor
    rintro ⟨w, hw⟩
    have h := congrArg (embedding_of_isReal hw) hb
    rw [map_pow, map_neg, map_ofNat] at h
    linarith [sq_nonneg (embedding_of_isReal hw b)]
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    have := card_add_two_mul_card_eq_rank K
    omega
  have ht (u : (𝓞 K)ˣ) : u ∈ NumberField.Units.torsion K := by
    apply (NumberField.Units.mem_torsion K).mpr
    intro w
    have e := NumberField.Units.sum_mult_mul_log u
    have hsub := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    rw [Fintype.sum_eq_single w (fun v hv => (hv (hsub.elim v w)).elim)] at e
    have hl := (mul_eq_zero.mp e).resolve_left mult_coe_ne_zero
    rw [← Real.exp_log (NumberField.Units.pos_at_place u w), hl, Real.exp_zero]
  exact Finite.of_injective (fun u => (⟨u, ht u⟩ : NumberField.Units.torsion K))
    fun _ _ h => congrArg Subtype.val h

private noncomputable def ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) : ℤ :=
  FractionalIdeal.count K v (toPrincipalIdeal (𝓞 K) K x)

private theorem ord_mul (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ) :
    ord v (x * y) = ord v x + ord v y := by
  unfold ord
  rw [map_mul, Units.val_mul, FractionalIdeal.count_mul K v (Units.ne_zero _) (Units.ne_zero _)]

private theorem ord_pow (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℕ) :
    ord v (x ^ n) = n * ord v x := by
  unfold ord
  rw [map_pow, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow]

private theorem unit_power (x : Kˣ) (hx : ∀ v : HeightOneSpectrum (𝓞 K), ord v x = 0) :
    x ^ Nat.card (𝓞 K)ˣ = 1 := by
  have hi := FractionalIdeal.finprod_heightOneSpectrum_factorization' K
    (toPrincipalIdeal (𝓞 K) K x).ne_zero
  have he : FractionalIdeal.spanSingleton (𝓞 K)⁰ (1 : K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) := by
    unfold ord at hx
    simp only [hx, zpow_zero, finprod_one] at hi
    rw [map_one, ← coe_toPrincipalIdeal, hi]
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp he
  change (u : 𝓞 K) • (1 : K) = (x : K) at hu
  rw [Algebra.smul_def, mul_one] at hu
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, ← hu, ← map_pow, ← Units.val_pow_eq_pow_val,
    pow_card_eq_one', Units.val_one, map_one, Units.val_one]

/-- Multiplying any finite divisor by the class number makes it principal. -/
private theorem class_multiple (m : HeightOneSpectrum (𝓞 K) → ℤ)
    (hm : ∀ᶠ v in cofinite, m v = 0) :
    ∃ z : Kˣ, ∀ v, ord v z = (classNumber K : ℤ) * m v := by
  classical
  let f : HeightOneSpectrum (𝓞 K) →₀ ℤ :=
    Finsupp.mk hm.toFinset m fun _ => hm.mem_toFinset
  let J : FractionalIdeal (𝓞 K)⁰ K :=
    f.prod fun v n => (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ n
  have hn : J ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun v _ => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  let I := Units.mk0 J hn
  have hI : I ^ classNumber K ∈ (toPrincipalIdeal (𝓞 K) K).range := by
    apply (QuotientGroup.eq_one_iff _).mp
    let Q := (FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ (toPrincipalIdeal (𝓞 K) K).range
    have hc : classNumber K = Nat.card Q := by
      rw [← Nat.card_congr (ClassGroup.equiv (R := 𝓞 K) K).toEquiv, Nat.card_eq_fintype_card]
      rfl
    rw [hc, QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  obtain ⟨z, hz⟩ := hI
  refine ⟨z, fun v => ?_⟩
  rw [ord, hz, Units.val_pow_eq_pow_val, FractionalIdeal.count_pow]
  exact congrArg ((classNumber K : ℤ) * ·) (FractionalIdeal.count_finsuppProd K v f)


private theorem ord_div (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ) :
    ord v (x / y) = ord v x - ord v y := by
  rw [eq_sub_iff_add_eq, ← ord_mul, div_mul_cancel]

private theorem normalized (c : ℕ → Kˣ)
    (hc : ∀ n k : ℕ, 0 < n → 0 < k → n ∣ k → ∃ t : Kˣ, c k = c n * t ^ n)
    (m : HeightOneSpectrum (𝓞 K) → ℤ) (hm : ∀ᶠ v in cofinite, m v = 0)
    (hv : ∀ n : ℕ, 0 < n → ∀ v, (n : ℤ) ∣ ord v (c n) - m v) (n : ℕ) (hn : 0 < n) :
    ∃ z : Kˣ, (∀ v, ord v z = m v) ∧ ∃ u : Kˣ, c n = z * u ^ n := by
  let k := n * classNumber K
  have hpos : 0 < k := Nat.mul_pos hn (classNumber_pos K)
  let q := fun v => (ord v (c k) - m v) / (k : ℤ)
  have hq : ∀ᶠ v in cofinite, q v = 0 := by
    have hfin : ∀ᶠ v in cofinite, ord v (c k) = 0 :=
      FractionalIdeal.finite_factors (toPrincipalIdeal (𝓞 K) K (c k) : FractionalIdeal (𝓞 K)⁰ K)
    filter_upwards [hfin, hm] with v h₁ h₂
    simp [q, h₁, h₂]
  obtain ⟨w, hw⟩ := class_multiple q hq
  refine ⟨c k / w ^ n, fun v => ?_, ?_⟩
  · have he : (k : ℤ) * q v = ord v (c k) - m v := Int.mul_ediv_cancel' (hv k hpos v)
    rw [ord_div, ord_pow, hw, ← mul_assoc, ← Nat.cast_mul, he, sub_sub_cancel]
  · obtain ⟨t, ht⟩ := hc n k hn hpos (dvd_mul_right n _)
    refine ⟨w / t, ?_⟩
    rw [ht, div_pow]
    rw [← mul_div_assoc, div_mul_cancel, mul_div_cancel_right]

private theorem common_rep (c : ℕ → Kˣ)
    (hc : ∀ n k : ℕ, 0 < n → 0 < k → n ∣ k → ∃ t : Kˣ, c k = c n * t ^ n)
    (m : HeightOneSpectrum (𝓞 K) → ℤ) (hm : ∀ᶠ v in cofinite, m v = 0)
    (hv : ∀ n : ℕ, 0 < n → ∀ v, (n : ℤ) ∣ ord v (c n) - m v)
    [Finite (𝓞 K)ˣ] :
    ∃ z : Kˣ, ∀ n : ℕ, 0 < n → ∃ u : Kˣ, c n = z * u ^ n := by
  let e := Nat.card (𝓞 K)ˣ
  have he : 0 < e := Nat.card_pos
  obtain ⟨z, hz, u, hu⟩ := normalized c hc m hm hv e he
  refine ⟨z, fun n hn => ?_⟩
  have hk := Nat.mul_pos he hn
  obtain ⟨w, hw, v, hkv⟩ := normalized c hc m hm hv (e * n) hk
  obtain ⟨s, hs⟩ := hc e (e * n) he hk (dvd_mul_right e n)
  obtain ⟨t, ht⟩ := hc n (e * n) hn hk (dvd_mul_left n e)
  have heq : w = z * (u * s / v ^ n) ^ e := by
    rw [div_pow, mul_pow, ← pow_mul, Nat.mul_comm n e, ← mul_div_assoc, ← mul_assoc,
      ← hu, ← hs, hkv, mul_div_cancel_right]
  have hz0 (p : HeightOneSpectrum (𝓞 K)) : ord p (u * s / v ^ n) = 0 := by
    have hh : ord p w = ord p z := (hw p).trans (hz p).symm
    rw [heq, ord_mul, ord_pow, add_eq_left] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Int.natCast_ne_zero.mpr he.ne')
  have hwz : w = z := by rw [heq, show (u * s / v ^ n) ^ e = 1 from unit_power _ hz0, mul_one]
  refine ⟨v ^ e / t, ?_⟩
  rw [div_pow, ← pow_mul, ← mul_div_assoc, ← hwz, ← hkv, ht, mul_div_cancel_right]

/-- §9.1. A compatible family of power classes with finitely supported integral
valuations on split primes and anti-invariant valuations elsewhere is represented
by one element. The representatives at positive levels are indexed by n. -/
public theorem sec9_1_common_representative_proof {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (b : K) (hb : b ^ 2 = -19)
    (c : ℕ → Kˣ)
    (hc : ∀ n k : ℕ, 0 < n → 0 < k → n ∣ k → ∃ t : Kˣ, c k = c n * t ^ n)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (m : HeightOneSpectrum (𝓞 K) → ℤ)
    (hm : ∀ᶠ v in Filter.cofinite, m v = 0)
    (hs : ∀ n : ℕ, 0 < n → ∀ v ∈ S, (n : ℤ) ∣
      FractionalIdeal.count K v (toPrincipalIdeal (𝓞 K) K (c n)) - m v)
    (ha : ∀ n : ℕ, 0 < n → ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → (n : ℤ) ∣
      2 * FractionalIdeal.count K v (toPrincipalIdeal (𝓞 K) K (c n))) :
    ∃ z : Kˣ, ∀ n : ℕ, 0 < n → ∃ u : Kˣ, c n = z * u ^ n := by
  classical
  have : Finite (𝓞 K)ˣ := finite_units hK b hb
  let M := fun v => if v ∈ S then m v else 0
  have hM : ∀ᶠ v in cofinite, M v = 0 := by
    filter_upwards [hm] with v hv
    simp [M, hv]
  apply common_rep c hc M hM
  intro n hn v
  by_cases hv : v ∈ S
  · simpa only [M, ite_eq_left hv, ord] using hs n hn v hv
  · simp only [M, ite_eq_right hv, sub_zero]
    have h2 := Nat.mul_pos (show 0 < 2 by decide) hn
    have hx : ((2 * n : ℕ) : ℤ) ∣ 2 * ord v (c (2 * n)) := ha _ h2 v hv
    rw [Nat.cast_mul, Nat.cast_ofNat, Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at hx
    obtain ⟨t, ht⟩ := hc n (2 * n) hn h2 (dvd_mul_left _ _)
    rw [ht, ord_mul, ord_pow] at hx
    exact (dvd_add_left (dvd_mul_right (n : ℤ) (ord v t))).mp hx

end SectionConjecture
