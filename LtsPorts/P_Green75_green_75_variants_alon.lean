-- Declared port, not solved by the submitter.
-- Statement: Green75.green_75.variants.alon (google-deepmind/formal-conjectures).
-- Original proof: @unknown on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/eeadbff495da1c7b829560f0a4128c9810be5c06/proofs/Green75.green_75.variants.alon.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_Green75_green_75_variants_alon (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_Green75_green_75_variants_alon.solution; otherwise unchanged.

import FormalConjectures.GreensOpenProblems.«75»

/-! An explicit set of twelve lattice points (invariant under the linear map of order three
`(a, b) ↦ (-b, a - b)`) such that every line through two of its points has imbalance at least
`2`. The side counts are computed over the integers and transported to the reals. -/

open scoped Finset

namespace LtsPort.P_Green75_green_75_variants_alon

def P : Finset (ℤ × ℤ) :=
  {(-3, -2), (2, -1), (1, 3), (3, -2), (2, 5), (-5, -3), (1, 0), (0, 1), (-1, -1), (1, -1),
    (1, 2), (-2, -1)}

def c (p q x : ℤ × ℤ) : ℤ := (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)

def E : (ℤ × ℤ) ↪ (ℝ × ℝ) :=
  ⟨fun p => (p.1, p.2), fun _ _ h => Prod.ext (Int.cast_injective (congrArg Prod.fst h))
    (Int.cast_injective (congrArg Prod.snd h))⟩

lemma a (p : ℤ × ℤ) : E p = ((p.1 : ℝ), (p.2 : ℝ)) := rfl

lemma k (p q x : ℤ × ℤ) : Green75.cross (E p) (E q) (E x) = c p q x := by
  simp [Green75.cross, c, a]

end LtsPort.P_Green75_green_75_variants_alon

theorem LtsPort.P_Green75_green_75_variants_alon.ported_proof : type_of% @Green75.green_75.variants.alon := by
  refine ⟨LtsPort.P_Green75_green_75_variants_alon.P.map LtsPort.P_Green75_green_75_variants_alon.E, by simp [LtsPort.P_Green75_green_75_variants_alon.P], fun p hp q hq hpq => ?_⟩
  obtain ⟨p, hp', rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨q, hq', rfl⟩ := Finset.mem_map.mp hq
  have h : ∀ p ∈ LtsPort.P_Green75_green_75_variants_alon.P, ∀ q ∈ LtsPort.P_Green75_green_75_variants_alon.P, p ≠ q →
      2 ≤ |((#{x ∈ LtsPort.P_Green75_green_75_variants_alon.P | 0 < LtsPort.P_Green75_green_75_variants_alon.c p q x} : ℕ) : ℤ) - (#{x ∈ LtsPort.P_Green75_green_75_variants_alon.P | LtsPort.P_Green75_green_75_variants_alon.c p q x < 0} : ℕ)| := by
    decide
  simpa [Green75.imbalance, Green75.leftCount, Green75.rightCount, Finset.filter_map,
    Function.comp_def, LtsPort.P_Green75_green_75_variants_alon.k] using h p hp' q hq' (by aesop)


open scoped Finset

namespace Green75

-- Prove exactly the statement of Green75.green_75.variants.alon; do not change it.
theorem LtsPort.P_Green75_green_75_variants_alon.solution :
    ∃ X : Finset (ℝ × ℝ), 2 ≤ #X ∧ ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 2 ≤ imbalance X p q := by
  exact _root_.LtsPort.P_Green75_green_75_variants_alon.ported_proof

end Green75
