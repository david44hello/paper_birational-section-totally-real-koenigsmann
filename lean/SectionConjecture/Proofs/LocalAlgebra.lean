-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SectionConjecture.Defs
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.Ring

namespace SectionConjecture

/-- Interpolation at two elements whose difference is invertible. -/
public theorem lemma_7_2_interpolation_proof {R : Type*} [CommRing R] [IsLocalRing R] (x y : R)
    (hx : IsUnit x) (hy : ¬ IsUnit y) : Algebra.adjoin R {((x, y) : R × R)} = ⊤ := by
  have hxy : IsUnit (x - y) :=
    (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      (show IsUnit (x - y + y) by rwa [sub_add_cancel])).resolve_right hy
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hxy
  let A := Algebra.adjoin R {((x, y) : R × R)}
  apply top_unique
  rintro ⟨u, v⟩ _
  have hm : (x, y) ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
  have hp := A.add_mem (A.algebraMap_mem v)
    (A.mul_mem (A.algebraMap_mem ((u - v) * z)) (A.sub_mem hm (A.algebraMap_mem y)))
  have he : algebraMap R (R × R) v +
      algebraMap R (R × R) ((u - v) * z) * ((x, y) - algebraMap R (R × R) y) = (u, v) := by
    apply Prod.ext
    · change v + (u - v) * z * (x - y) = u
      rw [mul_assoc, mul_comm z, hz, mul_one]
      ring
    · change v + (u - v) * z * (y - y) = v
      ring
  rwa [he] at hp

end SectionConjecture
