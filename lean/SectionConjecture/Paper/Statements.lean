-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
public import SectionConjecture.Proofs.HenselianPlace
public import SectionConjecture.Proofs.MarkedDiscriminant
public import SectionConjecture.Proofs.EvenDiscriminant
public import SectionConjecture.Proofs.Representatives
public import SectionConjecture.Proofs.PowerClasses
public import SectionConjecture.Proofs.Sextics
public import SectionConjecture.Proofs.RationalInterpolation
public import SectionConjecture.Proofs.Places
public import SectionConjecture.Proofs.LocalAlgebra
public import SectionConjecture.Proofs.Interpolation
public import SectionConjecture.Proofs.Elementary
public import SectionConjecture.Proofs.Cubics
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Henselian

/-!
# Statements

One theorem per formalized claim of the paper *The birational section conjecture over totally
real fields and Koenigsmann's Galois characterization conjecture*. Each docstring names the
section of the paper. Theorems A, B and C need results that Lean's library does not have: the
birational and henselian theory of absolute Galois groups of fields (the groups themselves are
defined there), potential automorphy, Hilbert modular forms, Shimura curves and abelian
varieties; `CLAIM_MAP.tsv` records what is outside the formalization. The statements below are:
the order computation in Lemma 2.1; the explicit
algebra of §3 (the quaternion order, the marking residues, the rational interpolation, the
cubics and the invariants of binary sextics); the substitution of §4.3; the Frobenius inversion
of §5.2; the interpolation in the proof of Lemma 7.2; the class number inputs of §9.1; the
simultaneous rationality of §9.2 from equation (17); and, in §10, the uniqueness, divisibility
and henselianity parts of Theorem C and the absence of ramification in the proof of Theorem B.
-/

@[expose] public section

open Polynomial

namespace SectionConjecture

/-! ## §2 Local information from an abstract group -/

/-- Lemma 2.1 (in its proof): modulo `p^m − 1` the order of `p` is `m`, for every `m ≥ 2`. -/
theorem lemma_2_1_order (p m : ℕ) (hp : p.Prime) (hm : 2 ≤ m) :
    orderOf (p : ZMod (p ^ m - 1)) = m :=
  lemma_2_1_order_proof p m hp hm

/-! ## §3 The real multiplication family -/

open Quaternion in
/-- Lemma 3.1 (in its proof): in `𝓑 = (2, −3)_ℚ` with `i² = 2`, `j_B² = −3`, `ij_B = −j_Bi` and
`μ = 2j_B + ij_B`: `i` anticommutes with `μ`, so the involution `a ↦ μ⁻¹a*μ` fixes `i`
(written `i*μ = μi`); `μ² = −6`; `j_B = (2 − i)μ/2`; and changing the sign of `i` alone sends
`j_B` to `3j_B + 2ij_B`. -/
theorem lemma_3_1_quaternion :
    quatI * quatI = 2 ∧ quatJB * quatJB = -3 ∧ quatI * quatJB = -(quatJB * quatI) ∧
      quatMu * quatI = -(quatI * quatMu) ∧ star quatI * quatMu = quatMu * quatI ∧
      quatMu * quatMu = -6 ∧ (2 - quatI) * quatMu = 2 * quatJB ∧
      (2 + quatI) * quatMu = 2 * (3 * quatJB + 2 * (quatI * quatJB)) :=
  lemma_3_1_quaternion_proof

/-- §3.1, the residue arithmetic (square classes in `ℚ^×/ℚ^{×2}`). With the residue
`(−1)^{v(a)v(b)} a^{v(b)} b^{−v(a)}` of `(a, b) = (−6j, −2(27j + 16))`: at `j = 0` it is
`(−32)^{−1}`, of class `−2`; at `∞` it is `−(−54)/(−6)`, of class `−1`; at `j = −16/27` it is
`−6·(−16/27)`, of class `2`. For `B_* = (2δ, −6ε)`: at `z₂` the residue `2·(−1)` has class `−2`,
and at `z₃` the residue `−2(−6)(−3)` has class `−1`. -/
theorem sec3_1_residue_arithmetic :
    SqClassEq ((-2 * (27 * 0 + 16) : ℚ)⁻¹) (-2) ∧ SqClassEq (-(-2 * 27) / (-6) : ℚ) (-1) ∧
      SqClassEq (-6 * (-16 / 27) : ℚ) 2 ∧ SqClassEq (2 * (-1) : ℚ) (-2) ∧
      SqClassEq (-2 * (-6) * (-3) : ℚ) (-1) :=
  sec3_1_residue_arithmetic_proof

/-- §3.2, after display (3): `z² − 2y² = t² + 16`, for `t = (16 + 2y² − a²)/(2a)`, `z = a + t`
and `a ≠ 0`. -/
theorem sec3_2_norm_identity {k : Type*} [Field k] [CharZero k] (a y : k) (ha : a ≠ 0) :
    interpZ a y ^ 2 - 2 * y ^ 2 = interpT a y ^ 2 + 16 :=
  sec3_2_norm_identity_proof a y ha

/-- §3.2: with `j = −(t² + 16)/27` the obstruction `(−6j, −2(27j + 16))` becomes
`(2(t² + 16)/9, 2t²)`, which for `t ≠ 0` is `(2(t² + 16)/9, 2)` up to squares; and `2` is the norm of
`2 + √2` (with `r` standing for `√2`). -/
theorem sec3_2_obstruction {k : Type*} [Field k] [CharZero k] (t r : k) (hr : r ^ 2 = 2) :
    -6 * interpJ t = 2 * (t ^ 2 + 16) / 9 ∧ -2 * (27 * interpJ t + 16) = 2 * t ^ 2 ∧
      (2 + r) * (2 - r) = 2 :=
  sec3_2_obstruction_proof t r hr

/-- §3.2: there is `a ∈ ℚ[u]` congruent to `4(1 + u²/19) − u/2` modulo `u(u² + 19)` and to
`u − 1` modulo `(u − 1)²`. -/
theorem sec3_2_interpolant_exists :
    ∃ a : ℚ[X], X * (X ^ 2 + 19) ∣ a - (C 4 * (1 + C (1 / 19) * X ^ 2) - C (1 / 2) * X) ∧
      (X - C 1) ^ 2 ∣ a - (X - C 1) :=
  sec3_2_interpolant_exists_proof

/-- §3.2, the values: for every such `a`, with `y = −9u²/76`,
`(a, y, t, z)(0) = (4, 0, 0, 4)` and `(a, y, t, z)(b) = (−b/2, 9/4, 13b/8, 9b/8)` for `b² = −19`;
`(13b/8)² + 16 = −2187/64 = (9b/8)² − 2(9/4)²`; and `j(0) = −16/27`, `j(b) = j(−b) = 81/64`. -/
theorem sec3_2_values (a : ℚ[X])
    (h₁ : X * (X ^ 2 + 19) ∣ a - (C 4 * (1 + C (1 / 19) * X ^ 2) - C (1 / 2) * X))
    (h₂ : (X - C 1) ^ 2 ∣ a - (X - C 1))
    (L : Type*) [Field L] [CharZero L] (b : L) (hb : b ^ 2 = -19) :
    a.eval 0 = 4 ∧ (-9 * 0 ^ 2 / 76 : ℚ) = 0 ∧ interpT (a.eval 0) (-9 * 0 ^ 2 / 76) = 0 ∧
      interpZ (a.eval 0) (-9 * 0 ^ 2 / 76) = 4 ∧
      interpJ (interpT (a.eval 0) (-9 * 0 ^ 2 / 76)) = -16 / 27 ∧
      aeval b a = -b / 2 ∧ -9 * b ^ 2 / 76 = 9 / 4 ∧
      interpT (aeval b a) (-9 * b ^ 2 / 76) = 13 * b / 8 ∧
      interpZ (aeval b a) (-9 * b ^ 2 / 76) = 9 * b / 8 ∧
      (13 * b / 8) ^ 2 + 16 = -2187 / 64 ∧ (9 * b / 8) ^ 2 - 2 * (9 / 4) ^ 2 = -2187 / 64 ∧
      interpJ (interpT (aeval b a) (-9 * b ^ 2 / 76)) = 81 / 64 ∧
      interpJ (interpT (aeval (-b) a) (-9 * (-b) ^ 2 / 76)) = 81 / 64 :=
  sec3_2_values_proof a h₁ h₂ L b hb

/-- §3.2, the pole at `u = 1`: for every such `a`, with `y = −9u²/76` and
`N = 16 + 2y² − a²` (so `t = N/(2a)` and `j = −(N² + 64a²)/(108a²)`): `a(1) = 0`, `a'(1) = 1`
and `N(1) ≠ 0`, so `a` has a simple zero at `1` and `t` a simple pole; the numerator of `j` does
not vanish at `1` and its denominator `a²` vanishes to order two, so `j` has a pole of order two. -/
theorem sec3_2_pole (a : ℚ[X])
    (h₁ : X * (X ^ 2 + 19) ∣ a - (C 4 * (1 + C (1 / 19) * X ^ 2) - C (1 / 2) * X))
    (h₂ : (X - C 1) ^ 2 ∣ a - (X - C 1)) :
    a.eval 1 = 0 ∧ (derivative a).eval 1 = 1 ∧
      (C 16 + C 2 * (C (-9 / 76) * X ^ 2) ^ 2 - a ^ 2).eval 1 ≠ 0 ∧
      a.rootMultiplicity 1 = 1 ∧
      ((C 16 + C 2 * (C (-9 / 76) * X ^ 2) ^ 2 - a ^ 2) ^ 2 + C 64 * a ^ 2).eval 1 ≠ 0 ∧
      (a ^ 2).rootMultiplicity 1 = 2 :=
  sec3_2_pole_proof a h₁ h₂

/-- §3.3: the cubic discriminants are `2¹⁴3³` for `F₋₂₄` (with `r² = 2`) and `13824²` for
`F₋₁₉` (with `b² = −19`). -/
theorem sec3_3_cubic_discr {k : Type*} [Field k] [CharZero k] (r b : k) (hr : r ^ 2 = 2)
    (hb : b ^ 2 = -19) :
    (cubicFm24 r).discr = 2 ^ 14 * 3 ^ 3 ∧ (cubicFm19 b).discr = 13824 ^ 2 :=
  sec3_3_cubic_discr_proof r b hr hb

/-- §3.3: the elliptic invariants `256(B² − 3AC)³/(A² disc F)` of the cubic and of its reversed
cubic are `1728(1399 ∓ 988√2)` for `F₋₂₄` (with `r² = 2`) and both `−96³` for `F₋₁₉`
(with `b² = −19`). -/
theorem sec3_3_j_invariants {k : Type*} [Field k] [CharZero k] (r b : k) (hr : r ^ 2 = 2)
    (hb : b ^ 2 = -19) :
    cubicJInv (cubicFm24 r) = 1728 * (1399 - 988 * r) ∧
      cubicJInv (cubicFm24 r).reverse = 1728 * (1399 + 988 * r) ∧
      cubicJInv (cubicFm19 b) = -96 ^ 3 ∧ cubicJInv (cubicFm19 b).reverse = -96 ^ 3 :=
  sec3_3_j_invariants_proof r b hr hb

/-- §3.4, the first comparison: for `j = −16/27` take `s = 4√2/3` (so `s² = −6j`) and `v = 0`
(so `v² = 9s² − 32 = 0`); then `G` is `−4` times the homogenization of `F₋₂₄(X²)` with the
variables interchanged (with `r` standing for `√2`). -/
theorem sec3_4_first_comparison {k : Type*} [Field k] [CharZero k] (r : k) (hr : r ^ 2 = 2) :
    (4 * r / 3) ^ 2 = -6 * (-16 / 27 : k) ∧ 9 * (4 * r / 3) ^ 2 - 32 = 0 ∧
      sexticPoly (sexticG (4 * r / 3) 0) = C (-4) * ((cubicFm24 r).comp (X ^ 2)).reverse :=
  sec3_4_first_comparison_proof r hr

/-- §3.4, the normalization check: for `a₀ = a₆ = 1`, `a₃² = 1/10` and the other coefficients
zero, `U = 0`, `R` has only `R₂ = 3/5` nonzero, and `I, J` are both nonzero. -/
theorem sec3_4_normalization {k : Type*} [Field k] [CharZero k] (c : k) (hc : c ^ 2 = 1 / 10) :
    invU ![1, 0, 0, c, 0, 0, 1] = 0 ∧ covR ![1, 0, 0, c, 0, 0, 1] = ![0, 0, 3 / 5, 0, 0] ∧
      quartI (covR ![1, 0, 0, c, 0, 0, 1]) ≠ 0 ∧ quartJ (covR ![1, 0, 0, c, 0, 0, 1]) ≠ 0 :=
  sec3_4_normalization_proof c hc

/-- §3.4: for `G`, with `s² = x` and `v² = 9x − 32`, `U = (1152/5)(6 − x)` and
`R = (192/25)(12 + 22s + 3x, v(s − 3), x − 12, v(−s − 3), 12 − 22s + 3x)`. -/
theorem sec3_4_G_invariants {k : Type*} [Field k] [CharZero k] (s v x : k) (hs : s ^ 2 = x)
    (hv : v ^ 2 = 9 * x - 32) :
    invU (binCoord (sexticG s v)) = 1152 / 5 * (6 - x) ∧
      covR (binCoord (sexticG s v)) =
        (192 / 25 : k) • ![12 + 22 * s + 3 * x, v * (s - 3), x - 12, v * (-s - 3),
          12 - 22 * s + 3 * x] :=
  sec3_4_G_invariants_proof s v x hs hv

/-- §3.4, the comparison at `j = 81/64` (so `x = s² = −243/32` and `v² = 9x − 32`) of `G` with
`G'`, the homogenization of `F₋₁₉(X²)`: the values of `U` are `3132` and `1856`, with ratio
`λ = 27/16`; after division by `32/75`, the quartics `R(G)/λ` and `R(G')` have the displayed
coordinates; and both give `I = 1320240` and `J = −249675200`. -/
theorem sec3_4_comparison_81_64 {k : Type*} [Field k] [CharZero k] (s v b : k)
    (hs : s ^ 2 = -243 / 32) (hv : v ^ 2 = 9 * (-243 / 32) - 32) (hb : b ^ 2 = -19) :
    invU (binCoord (sexticG s v)) = 3132 ∧ invU (binCoord (sexticGprime b)) = 1856 ∧
      invU (binCoord (sexticG s v)) = 27 / 16 * invU (binCoord (sexticGprime b)) ∧
      (75 / 32 : k) • ((27 / 16 : k)⁻¹ • covR (binCoord (sexticG s v))) =
        ![-115 + 704 * s / 3, 32 * v * (s - 3) / 3, -209, 32 * v * (-s - 3) / 3,
          -115 - 704 * s / 3] ∧
      (75 / 32 : k) • covR (binCoord (sexticGprime b)) =
        ![-867 + 27 * b, 0, -430, 0, -867 - 27 * b] ∧
      quartI ((75 / 32 : k) • ((27 / 16 : k)⁻¹ • covR (binCoord (sexticG s v)))) = 1320240 ∧
      quartJ ((75 / 32 : k) • ((27 / 16 : k)⁻¹ • covR (binCoord (sexticG s v)))) =
        -249675200 ∧
      quartI ((75 / 32 : k) • covR (binCoord (sexticGprime b))) = 1320240 ∧
      quartJ ((75 / 32 : k) • covR (binCoord (sexticGprime b))) = -249675200 :=
  sec3_4_comparison_81_64_proof s v b hs hv hb

/-- §3.4: for a cubic `F = AZ³ + BZ² + CZ + D`, `Δ(F(X²)) = −64·A·D·(disc F)²`. -/
theorem sec3_4_even_discr {k : Type*} [Field k] [CharZero k] (f : k[X])
    (hf : f.natDegree = 3) :
    (f.comp (X ^ 2)).discr = -64 * f.coeff 3 * f.coeff 0 * f.discr ^ 2 :=
  sec3_4_even_discr_proof f hf

/-- §3.4: `Δ(G) = 2³⁹3¹²x³` on `s² = x`, `v² = 9x − 32`, where the leading coefficient `−4 + 3s`
of `G` is nonzero (Mathlib's `Polynomial.discr` is the discriminant of a polynomial, so the
binary-form value at `s = 4/3` is outside this statement). -/
theorem sec3_4_G_discr {k : Type*} [Field k] [CharZero k] (s v x : k)
    (hs : s ^ 2 = x) (hv : v ^ 2 = 9 * x - 32) (hl : -4 + 3 * s ≠ 0) :
    (sexticPoly (sexticG s v)).discr = 2 ^ 39 * 3 ^ 12 * x ^ 3 :=
  sec3_4_G_discr_proof s v x hs hv hl

/-- §3.4, the comparison at `j = 81/64`: the discriminants of `G` and `G'` are `−2²⁴3²⁷` and
`−2⁴⁴3¹²`, with ratio `λ⁵`, `λ = 27/16`. -/
theorem sec3_4_discr_comparison {k : Type*} [Field k] [CharZero k] (s v b : k)
    (hs : s ^ 2 = -243 / 32) (hv : v ^ 2 = 9 * (-243 / 32) - 32) (hb : b ^ 2 = -19) :
    (sexticPoly (sexticG s v)).discr = -(2 ^ 24 * 3 ^ 27) ∧
      (sexticPoly (sexticGprime b)).discr = -(2 ^ 44 * 3 ^ 12) ∧
      (sexticPoly (sexticG s v)).discr =
        (27 / 16) ^ 5 * (sexticPoly (sexticGprime b)).discr :=
  sec3_4_discr_comparison_proof s v b hs hv hb

/-! ## §4 Compactification and local tests -/

/-- §4.3, display (4): `h(±b) = ±b` for `h(X) = (X + α(X² + 19))/(1 + c(X² + 19))` and
`b² = −19`; and at each finite input `y` with `y² + 19 ≠ 0` (and nonzero denominator) the value
`h(y)` depends affinely on `α`, with nonzero slope. -/
theorem sec4_3_substitution {k : Type*} [Field k] (b α c : k) (hb : b ^ 2 = -19) :
    hSubst α c b = b ∧ hSubst α c (-b) = -b ∧
      ∀ y : k, y ^ 2 + 19 ≠ 0 → 1 + c * (y ^ 2 + 19) ≠ 0 →
        (y ^ 2 + 19) / (1 + c * (y ^ 2 + 19)) ≠ 0 ∧
          ∀ α₁ α₂ : k, hSubst α₁ c y - hSubst α₂ c y =
            (α₁ - α₂) * ((y ^ 2 + 19) / (1 + c * (y ^ 2 + 19))) :=
  sec4_3_substitution_proof b α c hb

/-! ## §5 Finite ramification and modularity -/

/-- §5.2: if the eigenvalue ratio `ζ` has order three and `q ≡ −1 (mod 3)`, then raising to the
`q`-th power inverts `ζ` and does not fix it. -/
theorem sec5_2_frobenius_inverts {G : Type*} [Group G] (ζ : G) (hζ : orderOf ζ = 3) (q : ℕ)
    (hq : q % 3 = 2) : ζ ^ q = ζ⁻¹ ∧ ζ ^ q ≠ ζ :=
  sec5_2_frobenius_inverts_proof ζ hζ q hq

/-! ## §7 Integral centres -/

/-- Lemma 7.2 (in its proof): over a local ring `R` (such as `ℤ_p`), if one coordinate of
`π = (x, y) ∈ R × R` is a unit and the other is not, then `R[π] = R × R`. -/
theorem lemma_7_2_interpolation {R : Type*} [CommRing R] [IsLocalRing R] (x y : R)
    (hx : IsUnit x) (hy : ¬ IsUnit y) : Algebra.adjoin R {((x, y) : R × R)} = ⊤ :=
  lemma_7_2_interpolation_proof x y hx hy

/-! ## §9 The norm and the missing valuations -/

/-- §9.1: the Minkowski bound `(2/π)√19` of `K = ℚ(√−19)` is less than three. -/
theorem sec9_1_minkowski_bound : 2 / Real.pi * Real.sqrt 19 < 3 :=
  sec9_1_minkowski_bound_proof

/-- §9.1: the minimal polynomial `X² − X + 5` of `(1 + b)/2` has no root modulo `2` (the
computation behind "2 is inert"). -/
theorem sec9_1_two_inert : ∀ x : ZMod 2, x ^ 2 - x + 5 ≠ 0 :=
  sec9_1_two_inert_proof

open NumberField IsDedekindDomain in
/-- §9.1, the common representative: in `K = ℚ(b)`, `b² = −19`, let `c n` be a
representative of the class `c_n ∈ K^×/K^{×n}` for each `n > 0`, compatible under divisibility.
Suppose that at the primes of a set `S` (the split primes) the valuations of `c n` are congruent
modulo `n` to a finitely supported integral vector `m`, and that at every other prime twice the
valuation is divisible by `n` (anti-invariance under conjugation). Then one `z ∈ K^×` represents
every `c_n`. (The classes `c_n` themselves, by corestriction (15), and the local formula (16)
are not formalized.) -/
theorem sec9_1_common_representative {K : Type} [Field K] [NumberField K]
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
    ∃ z : Kˣ, ∀ n : ℕ, 0 < n → ∃ u : Kˣ, c n = z * u ^ n :=
  sec9_1_common_representative_proof hK b hb c hc S m hm hs ha

/-- §9.2, simultaneous rationality from equation (17). For each index `p`, `E p` is a field of
characteristic zero containing `b p` with `(b p)² = −19`; `S p` is the finite set of embeddings
`τ : F → E p` with finite coordinate `x p τ` (every other embedding represents `∞`); and for all
but finitely many translations `a ∈ F` and for both square roots `d` of `−19` the products of (17)
equal `r a + s a · d` with rational `r a, s a` independent of `p` (the coordinates of `z_a` in the
basis `1, b` of `K`), written with denominators cleared. Then either every coordinate is `∞`, or
there is `ξ ∈ F` whose image under every embedding is the corresponding coordinate. -/
theorem sec9_2_simultaneous_rationality {F : Type} [Field F] [CharZero F]
    {P : Type} (E : P → Type) [∀ p, Field (E p)] [∀ p, CharZero (E p)]
    (b : ∀ p, E p) (hb : ∀ p, b p ^ 2 = -19)
    (S : ∀ p, Finset (F →+* E p)) (x : ∀ p, (F →+* E p) → E p)
    (r s : F → ℚ)
    (h : ∀ p, ∀ᶠ a in Filter.cofinite, ∀ d : E p, d ^ 2 = -19 →
      (∏ τ ∈ S p, (τ a + x p τ - d)) =
        ((r a : E p) + (s a : E p) * d) * ∏ τ ∈ S p, (τ a + x p τ + d)) :
    (∀ p, S p = ∅) ∨
      ∃ ξ : F, ∀ p, ∀ τ : F →+* E p, τ ∈ S p ∧ x p τ = τ ξ :=
  sec9_2_simultaneous_rationality_proof E b hb S x r s h

/-! ## §10 The valuation and the section -/

/-- A Lean-only witness that the structure `FPlace` can be built: the identity place of `F`. -/
theorem fplace_exists (F : Type*) [Field F] : Nonempty (FPlace F F) :=
  fplace_exists_proof F

/-- Theorem C, the divisibility step (§10): if every `y ∈ L^×` is a constant times an `n`-th
power (restriction on Kummer classes `F^×/F^{×n} → L^×/L^{×n}` is onto), then every value of an
`F`-place of `L` is divisible by `n`, since constants have value zero. -/
theorem thmC_divisible {F L : Type*} [Field F] [Field L] [Algebra F L] (P : FPlace F L) (n : ℕ)
    (hK : ∀ y : L, y ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∃ w : L, y = algebraMap F L c * w ^ n) :
    ∀ y : L, y ≠ 0 → ∃ w : L, P.O.valuation y = P.O.valuation w ^ n :=
  thmC_divisible_proof P n hK

/-- Theorem C, uniqueness (§10): if every `y ∈ L^×` is a constant times a square (restriction on
Kummer classes for `n = 2` is onto) and `F` has a nonsquare, then any two `F`-places of `L` with
values in `F ∪ {∞}` take the same value at every element of `L`. -/
theorem thmC_uniqueness {F L : Type*} [Field F] [Field L] [Algebra F L]
    (hsq : ∀ y : L, y ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∃ w : L, y = algebraMap F L c * w ^ 2)
    (hns : ∃ d : F, ¬ IsSquare d) (P₁ P₂ : FPlace F L) : P₁.value = P₂.value :=
  thmC_uniqueness_proof hsq hns P₁ P₂

/-- Theorem C, power-class surjectivity (§10): if `F ⊂ L` in characteristic zero and
restriction `G_L → G_F` is an isomorphism (here: bijective, for a compatible embedding of the
algebraic closures), then for every `n > 0` every `y ∈ L^×` is a constant times an `n`-th power,
that is `F^×/F^{×n} → L^×/L^{×n}` is onto. -/
theorem thmC_power_classes {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    [Algebra F L] [Algebra (AlgebraicClosure F) (AlgebraicClosure L)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L)]
    (hres : Function.Bijective (Field.absoluteGaloisGroup.mapOfAlgebra F L))
    (n : ℕ) (hn : 0 < n) :
    ∀ y : L, y ≠ 0 → ∃ c : F, c ≠ 0 ∧ ∃ w : L, y = algebraMap F L c * w ^ n :=
  thmC_power_classes_proof hres n hn

/-- Theorem C, divisibility (§10), under the hypothesis of Theorem C: if restriction
`G_L → G_F` is an isomorphism, then every value of a given `F`-place of `L` is divisible by
every `n > 0`. (The existence of the place is not formalized.) -/
theorem thmC_divisible_of_restriction {F L : Type*} [Field F] [Field L] [CharZero F]
    [CharZero L] [Algebra F L] [Algebra (AlgebraicClosure F) (AlgebraicClosure L)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L)]
    (hres : Function.Bijective (Field.absoluteGaloisGroup.mapOfAlgebra F L))
    (P : FPlace F L) (n : ℕ) (hn : 0 < n) :
    ∀ y : L, y ≠ 0 → ∃ w : L, P.O.valuation y = P.O.valuation w ^ n :=
  thmC_divisible_of_restriction_proof hres P n hn

/-- Theorem C, uniqueness (§10), under the hypotheses of Theorem C: for a totally real number
field `F ⊂ L` with restriction `G_L → G_F` an isomorphism, any two `F`-places of `L` with values
in `F ∪ {∞}` take the same value at every element of `L`. (The existence of the place is not
formalized.) -/
theorem thmC_uniqueness_of_restriction {F L : Type*} [Field F] [Field L]
    [NumberField F] [NumberField.IsTotallyReal F] [CharZero L]
    [Algebra F L] [Algebra (AlgebraicClosure F) (AlgebraicClosure L)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L)]
    (hres : Function.Bijective (Field.absoluteGaloisGroup.mapOfAlgebra F L))
    (P₁ P₂ : FPlace F L) : P₁.value = P₂.value :=
  thmC_uniqueness_of_restriction_proof hres P₁ P₂

/-- Theorem C, henselianity (§10): if `F ⊂ L` in characteristic zero and restriction
`G_L → G_F` is injective (for a compatible embedding of the algebraic closures), then the
valuation ring of every `F`-place of `L` is a henselian local ring, that is, the valuation is
henselian. (The existence of the place is not formalized.) -/
theorem thmC_henselian_of_restriction {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
    [Algebra F L] [Algebra (AlgebraicClosure F) (AlgebraicClosure L)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure L)]
    (hinj : Function.Injective (Field.absoluteGaloisGroup.mapOfAlgebra F L))
    (P : FPlace F L) : HenselianLocalRing P.O :=
  thmC_henselian_of_restriction_proof hinj P

/-- Proof of Theorem B (§10): no ramification index greater than one is possible for a divisible
value group. If `Δ` is a divisible subgroup of a torsion-free abelian group `Γ` and every element
of `Γ` has a positive multiple in `Δ`, then `Δ = Γ`. -/
theorem thmB_no_ramification {Γ : Type*} [AddCommGroup Γ] (Δ : AddSubgroup Γ)
    (htf : ∀ (n : ℕ) (g : Γ), n ≠ 0 → n • g = 0 → g = 0)
    (hdiv : ∀ h ∈ Δ, ∀ n : ℕ, n ≠ 0 → ∃ h' ∈ Δ, n • h' = h)
    (hfin : ∀ g : Γ, ∃ n : ℕ, n ≠ 0 ∧ n • g ∈ Δ) : Δ = ⊤ :=
  thmB_no_ramification_proof Δ htf hdiv hfin

end SectionConjecture
