-- Declared port, not solved by the submitter.
-- Statement: Erdos739.erdos_739.variants.aleph_zero (google-deepmind/formal-conjectures).
-- Original proof: @LordMike on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/4a1a093a7a7209f4c15ded30bcba65070498bb2e/proofs/Erdos739.erdos_739.variants.aleph_zero.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_Erdos739_erdos_739_variants_aleph_zero (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_Erdos739_erdos_739_variants_aleph_zero.solution; otherwise unchanged.

import FormalConjectures.ErdosProblems.«739»

-- Problem: Erdős Problem 739 — aleph zero
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/739.lean:75 (declaration Erdos739.erdos_739.variants.aleph_zero)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Cardinal SimpleGraph



theorem LtsPort.P_Erdos739_erdos_739_variants_aleph_zero.ported_proof : type_of% @Erdos739.erdos_739.variants.aleph_zero := by
  intro V G hG
  have L : ∀ {W : Type _} {H : SimpleGraph W} {α : Type}, H.Coloring α → H.chromaticCardinal ≤ lift #α :=
    fun c => csInf_le' ⟨ULift _, by simp, ⟨.mk (fun v => ⟨c v⟩) fun h e => c.valid h (ULift.up.inj e)⟩⟩
  have hfin : ∀ n : ℕ, ∃ G' : G.Subgraph, G'.verts.Finite ∧ ¬ G'.coe.Colorable n := fun n => by
    by_contra hcon
    push Not at hcon
    obtain ⟨c⟩ : G.Colorable n := nonempty_hom_of_forall_finite_subgraph_hom fun G' h => (hcon G' h).some
    exact natCast_lt_aleph0.not_gt (by simpa using hG.trans_le (L c))
  choose S hSfin hScol using hfin
  refine ⟨⨆ n, S n, le_antisymm ?_ ?_⟩
  · have : Countable (⨆ n, S n).verts := (Subgraph.verts_iSup ▸ Set.countable_iUnion fun n => (hSfin n).countable : Set.Countable _).to_subtype
    obtain ⟨f, hf⟩ := exists_injective_nat (⨆ n, S n).verts
    simpa using L (.mk f fun h e => h.ne (hf e))
  · by_contra hlt
    push Not at hlt
    obtain ⟨C, hC, ⟨c⟩⟩ := csInf_mem (α := Cardinal) (s := {κ | ∃ (C : Type _) (_ : #C = κ), Nonempty ((⨆ n, S n).coe.Coloring C)}) ⟨_, _, rfl, ⟨.mk id fun h => h.ne⟩⟩
    have : Finite C := lt_aleph0_iff_finite.1 (hC.trans_lt hlt)
    have := Fintype.ofFinite C
    exact hScol _ (c.colorable.of_hom (Subgraph.inclusion (le_iSup S (Fintype.card C))))


open Cardinal SimpleGraph

namespace Erdos739

-- Prove exactly the statement of Erdos739.erdos_739.variants.aleph_zero; do not change it.
theorem LtsPort.P_Erdos739_erdos_739_variants_aleph_zero.solution :
    ∀ (V : Type u) (G : SimpleGraph V), ℵ₀ < G.chromaticCardinal →
      ∃ H : G.Subgraph, H.coe.chromaticCardinal = ℵ₀ := by
  exact _root_.LtsPort.P_Erdos739_erdos_739_variants_aleph_zero.ported_proof

end Erdos739
