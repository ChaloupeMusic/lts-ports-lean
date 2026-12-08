-- Declared port, not solved by the submitter.
-- Statement: KaplanskyUInvariant.u_invariant_values.variants.not_three (google-deepmind/formal-conjectures).
-- Original proof: @unknown on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/923901790627f81a328c3d637fc8a88b6e856f9e/proofs/KaplanskyUInvariant.u_invariant_values.variants.not_three.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_KaplanskyUInvariant_u_invariant_values_variants_not_three (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_KaplanskyUInvariant_u_invariant_values_variants_not_three.solution; otherwise unchanged.

import FormalConjectures.Paper.KaplanskyUInvariant

/-! Shorter proof of `KaplanskyUInvariant.u_invariant_values.variants.not_three`. -/

open QuadraticMap QuadraticForm

theorem LtsPort.P_KaplanskyUInvariant_u_invariant_values_variants_not_three.ported_proof : type_of% @KaplanskyUInvariant.u_invariant_values.variants.not_three := by
  rintro ⟨F, _, _, hmax, hub⟩
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hmax
  have := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hW : (weightedSumSquares F w).Anisotropic := fun v hv => by
    have := hQ _ (by rw [← e.map_app (e.symm v)]; simpa using hv); simpa using this
  have hm : Module.finrank F (Fin 3 → F) = 3 := by simp
  generalize Module.finrank F (Fin 3 → F) = m at w hW hm
  subst hm
  set a := w 0; set b := w 1; set c := w 2
  have h3 (x y z : F) (hxyz : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0) :
      x = 0 ∧ y = 0 ∧ z = 0 := by
    have hv := hW ![x, y, z] (by simp [Fin.sum_univ_three]; linear_combination hxyz)
    simpa [funext_iff, Fin.forall_fin_succ] using hv
  have ha : a ≠ 0 := fun ha0 => one_ne_zero (h3 1 0 0 (by rw [ha0]; ring)).1
  have h4 : 4 ∈ anisotropicDims F :=
    mem_anisotropicDims_iff.mpr ⟨weightedSumSquares F ![a, b, c, a * b * c], fun v hv => by
      simp [Fin.sum_univ_four] at hv
      by_cases hN : v 2 ^ 2 + a * b * v 3 ^ 2 = 0
      · obtain ⟨hz, hw, -⟩ := h3 (v 2) (a * v 3) 0 (by linear_combination a * hN)
        have hw' := (mul_eq_zero.1 hw).resolve_left ha
        obtain ⟨hx, hy, -⟩ := h3 (v 0) (v 1) 0
          (by linear_combination hv - c * v 2 * hz - a * b * c * v 3 * hw')
        ext i; fin_cases i <;> assumption
      · exact absurd (h3 (v 0 * v 2 + b * v 1 * v 3) (a * v 0 * v 3 - v 1 * v 2)
          (v 2 ^ 2 + a * b * v 3 ^ 2)
          (by linear_combination (v 2 ^ 2 + a * b * v 3 ^ 2) * hv)).2.2 hN⟩
  have := hub h4; omega

theorem LtsPort.P_KaplanskyUInvariant_u_invariant_values_variants_not_three.solution : type_of% @KaplanskyUInvariant.u_invariant_values.variants.not_three := @_root_.LtsPort.P_KaplanskyUInvariant_u_invariant_values_variants_not_three.ported_proof
