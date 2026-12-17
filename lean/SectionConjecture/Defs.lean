-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.Quaternion

/-!
# Definitions

The objects of §3 of the paper (the rational interpolation of §3.2, the binary sextics of
§§3.3–3.4 with their transvectant invariants, the cubics of §3.3), the substitution of §4.3,
and places with values in `F ∪ {∞}` (§1, used in §10).
-/

@[expose] public section

open Polynomial

namespace SectionConjecture

section Interpolation

variable {k : Type*} [Field k]

/-- §3.2, display (3): `t = (16 + 2y² − a²)/(2a)`. -/
def interpT (a y : k) : k := (16 + 2 * y ^ 2 - a ^ 2) / (2 * a)

/-- §3.2, display (3): `z = a + t`. -/
def interpZ (a y : k) : k := a + interpT a y

/-- §3.2, display (3): `j = −(t² + 16)/27`. -/
def interpJ (t : k) : k := -(t ^ 2 + 16) / 27

end Interpolation

section QuaternionOrder

open Quaternion

/-- Lemma 3.1: the element `i` of `𝓑 = (2, −3)_ℚ`, with `i² = 2` (`ℍ[ℚ, 2, 0, −3]` in Mathlib's
notation `ℍ[R, c₁, c₂, c₃]`: `i² = c₁ + c₂i`, `j² = c₃`). -/
def quatI : ℍ[ℚ, 2, 0, -3] := ⟨0, 1, 0, 0⟩

/-- Lemma 3.1: the element `j_B` of `𝓑 = (2, −3)_ℚ`, with `j_B² = −3`. -/
def quatJB : ℍ[ℚ, 2, 0, -3] := ⟨0, 0, 1, 0⟩

/-- Lemma 3.1: `μ = 2j_B + ij_B`. -/
def quatMu : ℍ[ℚ, 2, 0, -3] := 2 * quatJB + quatI * quatJB

end QuaternionOrder

section SquareClasses

variable {k : Type*} [Field k]

/-- `u` and `w` have the same square class in `k^×/k^{×2}`: `u = w·c²` for some nonzero `c`. -/
def SqClassEq (u w : k) : Prop := ∃ c : k, c ≠ 0 ∧ u = w * c ^ 2

end SquareClasses

section Sextics

variable {k : Type*} [Field k]

/-- §3.4: the binomial coordinates `a₀, …, a₆` of a binary sextic whose coefficients, in
descending order, are `c₀, …, c₆`: `aᵢ = cᵢ / C(6, i)` ("after dividing by the binomial
coefficients"). -/
def binCoord (c : Fin 7 → k) (i : Fin 7) : k := c i / (Nat.choose 6 i : k)

/-- §3.4: the reversed sextic, `aᵢ ↦ a₆₋ᵢ`. -/
def revSextic (a : Fin 7 → k) : Fin 7 → k := fun i => a (Fin.rev i)

/-- §3.4: the invariant `U = 2a₀a₆ − 12a₁a₅ + 30a₂a₄ − 20a₃²` in binomial coordinates. -/
def invU (a : Fin 7 → k) : k :=
  2 * a 0 * a 6 - 12 * a 1 * a 5 + 30 * a 2 * a 4 - 20 * a 3 ^ 2

/-- §3.4: `R₀ = 2(a₀a₄ − 4a₁a₃ + 3a₂²)`. -/
def covR0 (a : Fin 7 → k) : k := 2 * (a 0 * a 4 - 4 * a 1 * a 3 + 3 * a 2 ^ 2)

/-- §3.4: `R₁ = a₀a₅ − 3a₁a₄ + 2a₂a₃`. -/
def covR1 (a : Fin 7 → k) : k := a 0 * a 5 - 3 * a 1 * a 4 + 2 * a 2 * a 3

/-- §3.4: `R₂ = (a₀a₆ − 9a₂a₄ + 8a₃²)/3`. -/
def covR2 (a : Fin 7 → k) : k := (a 0 * a 6 - 9 * a 2 * a 4 + 8 * a 3 ^ 2) / 3

/-- §3.4: the quartic `R = (R₀, R₁, R₂, R₃, R₄)`, where `R₄, R₃` are obtained from `R₀, R₁` by
reversing the sextic. -/
def covR (a : Fin 7 → k) : Fin 5 → k :=
  ![covR0 a, covR1 a, covR2 a, covR1 (revSextic a), covR0 (revSextic a)]

/-- §3.4: the quartic invariant `I = R₀R₄ − 4R₁R₃ + 3R₂²`. -/
def quartI (R : Fin 5 → k) : k := R 0 * R 4 - 4 * R 1 * R 3 + 3 * R 2 ^ 2

/-- §3.4: the quartic invariant `J = R₀R₂R₄ + 2R₁R₂R₃ − R₂³ − R₀R₃² − R₄R₁²`. -/
def quartJ (R : Fin 5 → k) : k :=
  R 0 * R 2 * R 4 + 2 * R 1 * R 2 * R 3 - R 2 ^ 3 - R 0 * R 3 ^ 2 - R 4 * R 1 ^ 2

/-- §3.3: the rescaled sextic `G`,
`(−4+3s)X⁶ + 6vX⁵ + 3(28+9s)X⁴ − 4vX³ + 3(28−9s)X² + 6vX − (4+3s)`,
as its coefficients in descending order. -/
def sexticG (s v : k) : Fin 7 → k :=
  ![-4 + 3 * s, 6 * v, 3 * (28 + 9 * s), -4 * v, 3 * (28 - 9 * s), 6 * v, -(4 + 3 * s)]

/-- §3.4: `G'`, the homogenization of `F₋₁₉(X²)`, as its coefficients in descending order. -/
def sexticGprime (b : k) : Fin 7 → k := ![2, 0, -3 * (1 + 9 * b), 0, -3 * (1 - 9 * b), 0, 2]

/-- The polynomial `c₀X⁶ + c₁X⁵ + ⋯ + c₆` with the given coefficients in descending order. -/
noncomputable def sexticPoly (c : Fin 7 → k) : k[X] := ∑ i : Fin 7, C (c i) * X ^ (6 - (i : ℕ))

end Sextics

section Cubics

variable {k : Type*} [Field k]

/-- §3.3: `F₋₂₄(Z) = (1+√2)Z³ − 3(7−3√2)Z² − 3(7+3√2)Z + 1 − √2`, with `r` standing for `√2`. -/
noncomputable def cubicFm24 (r : k) : k[X] :=
  C (1 + r) * X ^ 3 - C (3 * (7 - 3 * r)) * X ^ 2 - C (3 * (7 + 3 * r)) * X + C (1 - r)

/-- §3.3: `F₋₁₉(Z) = 2Z³ − 3(1+9b)Z² − 3(1−9b)Z + 2`, with `b² = −19`. -/
noncomputable def cubicFm19 (b : k) : k[X] :=
  C 2 * X ^ 3 - C (3 * (1 + 9 * b)) * X ^ 2 - C (3 * (1 - 9 * b)) * X + C 2

/-- §3.3: the invariant `256(B² − 3AC)³ / (A² disc F)` of `F = AZ³ + BZ² + CZ + D`. -/
noncomputable def cubicJInv (f : k[X]) : k :=
  256 * (f.coeff 2 ^ 2 - 3 * f.coeff 3 * f.coeff 1) ^ 3 / (f.coeff 3 ^ 2 * f.discr)

end Cubics

section Substitution

variable {k : Type*} [Field k]

/-- §4.3, display (4): `h(X) = (X + α(X² + 19)) / (1 + c(X² + 19))`. -/
def hSubst (α c X : k) : k := (X + α * (X ^ 2 + 19)) / (1 + c * (X ^ 2 + 19))

end Substitution

section Places

/-- §1 and §10: an `F`-place of `L` with values in `F ∪ {∞}`: a valuation ring `O` of `L` with a
specified embedding of its residue field into `F` fixing `F`. Here the residue embedding is given
as a ring homomorphism `res : O → F` whose kernel is the maximal ideal of `O` and which is the
identity on `F`. -/
structure FPlace (F L : Type*) [Field F] [Field L] [Algebra F L] where
  /-- The valuation ring of the place. -/
  O : ValuationSubring L
  /-- The residue map, as an embedding of the residue field into `F`. -/
  res : O →+* F
  /-- The constants lie in `O` and the place fixes them. -/
  fixes : ∀ c : F, ∃ h : algebraMap F L c ∈ O, res ⟨algebraMap F L c, h⟩ = c
  /-- The kernel of the residue map is the maximal ideal of `O`. -/
  ker_eq : ∀ x : O, res x = 0 ↔ x ∈ IsLocalRing.maximalIdeal O

/-- The value of an `F`-place at `x ∈ L`: the residue of `x` if `x ∈ O`, and `∞` (written `none`)
otherwise ("its residue map extended by infinity off the valuation ring", §1). -/
noncomputable def FPlace.value {F L : Type*} [Field F] [Field L] [Algebra F L]
    (P : FPlace F L) (x : L) : Option F :=
  open Classical in if h : x ∈ P.O then some (P.res ⟨x, h⟩) else none

end Places

end SectionConjecture
