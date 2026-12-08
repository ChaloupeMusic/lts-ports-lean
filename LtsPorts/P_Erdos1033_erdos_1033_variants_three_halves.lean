-- Declared port, not solved by the submitter.
-- Statement: Erdos1033.erdos_1033.variants.three_halves (google-deepmind/formal-conjectures).
-- Original proof: @LordMike on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/7ffd78433b3054c8a6483ce8bef91218e458b01a/proofs/Erdos1033.erdos_1033.variants.three_halves.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_Erdos1033_erdos_1033_variants_three_halves (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_Erdos1033_erdos_1033_variants_three_halves.solution; otherwise unchanged.

import FormalConjectures.ErdosProblems.«1033»

-- Problem: Erdős Problem 1033 — three halves
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1033.lean:70 (declaration Erdos1033.erdos_1033.variants.three_halves)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

def G : SimpleGraph (Fin 23) where
  Adj u v := (u.1 < 9) ≠ (v.1 < 9) ∨ 9 ≤ u.1 ∧ u.1 + 7 = v.1 ∨ 9 ≤ v.1 ∧ v.1 + 7 = u.1
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel G.Adj := fun u v => by unfold G; infer_instance

theorem LtsPort.P_Erdos1033_erdos_1033_variants_three_halves.ported_proof : type_of% @Erdos1033.erdos_1033.variants.three_halves := by
  intro h
  obtain ⟨t, ht, hs⟩ := h 23 G (by decide +kernel)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.2
  have k : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → 2 * (G.degree a + G.degree b + G.degree c) < 69 := by
    decide +kernel
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hs
  have := k a b c (ht.1 (by simp) (by simp) hab) (ht.1 (by simp) (by simp) hac) (ht.1 (by simp) (by simp) hbc)
  omega


open Filter Finset

namespace Erdos1033

-- Prove exactly the statement of Erdos1033.erdos_1033.variants.three_halves; do not change it.
theorem LtsPort.P_Erdos1033_erdos_1033_variants_three_halves.solution :
    ¬ ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], n ^ 2 < 4 * #G.edgeFinset →
      ∃ t, G.IsNClique 3 t ∧ 3 * n ≤ 2 * ∑ v ∈ t, G.degree v := by
  exact _root_.LtsPort.P_Erdos1033_erdos_1033_variants_three_halves.ported_proof

end Erdos1033
