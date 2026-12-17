-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Invariants of binary sextics (§3.4)

Proofs of the normalization check, the invariants of `G`, and the comparison of `G` with `G'`
at `j = 81/64`. Each identity holds modulo the defining relations `s² = x`, `v² = 9x − 32`
(and `b² = −19`); the multipliers in `linear_combination` are the quotients of that reduction.
-/

@[expose] public section

namespace SectionConjecture

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
/-- The binomial coordinates of a sextic, written out. -/
lemma binCoord_eq (c : Fin 7 → k) :
    binCoord c = ![c 0, c 1 / 6, c 2 / 15, c 3 / 20, c 4 / 15, c 5 / 6, c 6] := by
  ext i
  fin_cases i <;> simp [binCoord, Nat.choose]

theorem sec3_4_normalization_proof (c : k) (hc : c ^ 2 = 1 / 10) :
    invU ![1, 0, 0, c, 0, 0, 1] = 0 ∧ covR ![1, 0, 0, c, 0, 0, 1] = ![0, 0, 3 / 5, 0, 0] ∧
      quartI (covR ![1, 0, 0, c, 0, 0, 1]) ≠ 0 ∧ quartJ (covR ![1, 0, 0, c, 0, 0, 1]) ≠ 0 := by
  have hR : covR (![1, 0, 0, c, 0, 0, 1] : Fin 7 → k) = ![0, 0, 3 / 5, 0, 0] := by
    ext i
    fin_cases i <;> simp [covR, covR0, covR1, covR2, revSextic]
    all_goals linear_combination (8 / 3) * hc
  refine ⟨?_, hR, ?_, ?_⟩
  · simp [invU]
    linear_combination (-20) * hc
  · rw [hR]
    simp [quartI]
  · rw [hR]
    simp [quartJ]

theorem sec3_4_G_invariants_proof (s v x : k) (hs : s ^ 2 = x) (hv : v ^ 2 = 9 * x - 32) :
    invU (binCoord (sexticG s v)) = 1152 / 5 * (6 - x) ∧
      covR (binCoord (sexticG s v)) =
        (192 / 25 : k) • ![12 + 22 * s + 3 * x, v * (s - 3), x - 12, v * (-s - 3),
          12 - 22 * s + 3 * x] := by
  rw [binCoord_eq]
  refine ⟨?_, ?_⟩
  · simp [invU, sexticG]
    linear_combination (-576 / 5) * hs + (-64 / 5) * hv
  · ext i
    fin_cases i <;> simp [covR, covR0, covR1, covR2, revSextic, sexticG]
    all_goals first
      | ring1
      | linear_combination (216 / 25) * hs + (8 / 5) * hv
      | linear_combination (168 / 25) * hs + (8 / 75) * hv

/-- The quartic `R(G)/λ`, divided by `32/75`, at `j = 81/64`. -/
lemma sec3_4_RG_81_64 (s v : k) (hs : s ^ 2 = -243 / 32) (hv : v ^ 2 = 9 * (-243 / 32) - 32) :
    (75 / 32 : k) • ((27 / 16 : k)⁻¹ • covR (binCoord (sexticG s v))) =
      ![-115 + 704 * s / 3, 32 * v * (s - 3) / 3, -209, 32 * v * (-s - 3) / 3,
        -115 - 704 * s / 3] := by
  rw [binCoord_eq]
  ext i
  fin_cases i <;> simp [covR, covR0, covR1, covR2, revSextic, sexticG]
  all_goals first
    | ring1
    | linear_combination (12 : k) * hs + (20 / 9) * hv
    | linear_combination (28 / 3) * hs + (4 / 27) * hv

/-- The quartic `R(G')`, divided by `32/75`. -/
lemma sec3_4_RGp (b : k) (hb : b ^ 2 = -19) :
    (75 / 32 : k) • covR (binCoord (sexticGprime b)) =
      ![-867 + 27 * b, 0, -430, 0, -867 - 27 * b] := by
  rw [binCoord_eq]
  ext i
  fin_cases i <;> simp [covR, covR0, covR1, covR2, revSextic, sexticGprime]
  all_goals first
    | linear_combination (729 / 16) * hb
    | linear_combination (729 / 32) * hb

theorem sec3_4_comparison_81_64_proof (s v b : k)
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
      quartJ ((75 / 32 : k) • covR (binCoord (sexticGprime b))) = -249675200 := by
  have hUG : invU (binCoord (sexticG s v)) = 3132 := by
    rw [binCoord_eq]
    simp [invU, sexticG]
    linear_combination (-576 / 5) * hs + (-64 / 5) * hv
  have hUGp : invU (binCoord (sexticGprime b)) = 1856 := by
    rw [binCoord_eq]
    simp [invU, sexticGprime]
    linear_combination (-486 / 5) * hb
  have hRG := sec3_4_RG_81_64 s v hs hv
  have hRGp := sec3_4_RGp b hb
  refine ⟨hUG, hUGp, by rw [hUG, hUGp]; norm_num, hRG, hRGp, ?_, ?_, ?_, ?_⟩
  · rw [hRG]
    simp [quartI]
    linear_combination (4096 * v ^ 2 / 9 - 495616 / 9) * hs + (-7552 : k) * hv
  · rw [hRG]
    simp [quartJ]
    linear_combination (103583744 / 9 - 2220032 * v ^ 2 / 9) * hs + (1680640 : k) * hv
  · rw [hRGp]
    simp [quartI]
    linear_combination (-729 : k) * hb
  · rw [hRGp]
    simp [quartJ]
    linear_combination (313470 : k) * hb

end SectionConjecture
