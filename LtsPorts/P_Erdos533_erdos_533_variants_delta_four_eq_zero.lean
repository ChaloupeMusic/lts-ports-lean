-- Declared port, not solved by the submitter.
-- Statement: Erdos533.erdos_533.variants.delta_four_eq_zero (google-deepmind/formal-conjectures).
-- Original proof: @unknown on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/3bf0aef540d369bd5155a63cf5a1cb4dca480b4a/proofs/Erdos533.erdos_533.variants.delta_four_eq_zero.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_Erdos533_erdos_533_variants_delta_four_eq_zero (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_Erdos533_erdos_533_variants_delta_four_eq_zero.solution; otherwise unchanged.

import FormalConjectures.ErdosProblems.«533»

/-! Averaging the degrees finds a vertex with a large, triangle-free neighborhood. -/

open Filter SimpleGraph Finset

theorem LtsPort.P_Erdos533_erdos_533_variants_delta_four_eq_zero.ported_proof : type_of% @Erdos533.erdos_533.variants.delta_four_eq_zero := by
  intro δ hδ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn G hG he
  classical
  obtain ⟨v, -, hv⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin n => δ * n) (g := fun v => (G.degree v : ℝ)) (by
    simp [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    nlinarith [mul_pos hδ (pow_pos (Nat.cast_pos.2 hn : (0:ℝ) < n) 2)])
  exact ⟨G.neighborFinset v, by simpa [G.card_neighborFinset_eq_degree] using hv.le, by
    simpa using CliqueFreeOn.of_succ G (n := 3) (hG.cliqueFreeOn (s := Set.univ)) (Set.mem_univ v)⟩


open Filter SimpleGraph

namespace Erdos533

-- Prove exactly the statement of Erdos533.erdos_533.variants.delta_four_eq_zero; do not change it.
open scoped Classical in
theorem LtsPort.P_Erdos533_erdos_533_variants_delta_four_eq_zero.solution :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          ∃ S : Finset (Fin n), c * n ≤ (S.card : ℝ) ∧
            G.CliqueFreeOn (S : Set (Fin n)) 3 := by
  exact _root_.LtsPort.P_Erdos533_erdos_533_variants_delta_four_eq_zero.ported_proof

end Erdos533
