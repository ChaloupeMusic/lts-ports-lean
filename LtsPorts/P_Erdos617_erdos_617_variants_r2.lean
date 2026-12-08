-- Declared port, not solved by the submitter.
-- Statement: Erdos617.erdos_617.variants.r2 (google-deepmind/formal-conjectures).
-- Original proof: @unknown on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/038b9635f0d5a497eefc762818fd76cc079018b0/proofs/Erdos617.erdos_617.variants.r2.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_Erdos617_erdos_617_variants_r2 (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_Erdos617_erdos_617_variants_r2.solution; otherwise unchanged.

import FormalConjectures.ErdosProblems.«617»

/-! Use the slope of an edge over the prime field to color the pair. For a
prescribed slope, use the repeated intercept in the selected vertex subtype.
This uses the original slope-coloring construction. -/

theorem LtsPort.P_Erdos617_erdos_617_variants_r2.ported_proof : type_of% @Erdos617.erdos_617.variants.r2 := by
  refine Nat.infinite_setOfPred_prime.mono fun p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  let e := ZMod.finEquiv p
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, by simp [ZMod.card, pow_two], Sym2.lift ⟨fun u v => e.symm ((u.2 - v.2) / (u.1 - v.1)), fun u v => by
    simp only [← neg_sub v.2, ← neg_sub v.1, neg_div_neg_eq]⟩, fun S hS k => ?_⟩
  obtain ⟨⟨u, a⟩, ⟨v, b⟩, h, c⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u : S => u.val.2 - e k * u.val.1) (by simp [hS, ZMod.card])
  have := Subtype.coe_injective.ne h
  exact ⟨u, a, v, b, this, e.symm_apply_eq.mpr ((div_eq_iff (sub_ne_zero.mpr fun h => this (Prod.ext h (by rwa [h, sub_left_inj] at c)))).mpr (by linear_combination c))⟩


namespace Erdos617

-- Prove exactly the statement of Erdos617.erdos_617.variants.r2; do not change it.
theorem LtsPort.P_Erdos617_erdos_617_variants_r2.solution :
    {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r^2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k}.Infinite := by
  exact _root_.LtsPort.P_Erdos617_erdos_617_variants_r2.ported_proof

end Erdos617
