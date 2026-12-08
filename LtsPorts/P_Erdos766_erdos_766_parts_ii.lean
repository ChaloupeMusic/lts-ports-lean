-- Declared port, not solved by the submitter.
-- Statement: Erdos766.erdos_766.parts.ii (google-deepmind/formal-conjectures).
-- Original proof: @unknown on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/7ffbca0359a65565a0867f86d676d76386431de5/proofs/Erdos766.erdos_766.parts.ii.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_Erdos766_erdos_766_parts_ii (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_Erdos766_erdos_766_parts_ii.solution; otherwise unchanged.

import FormalConjectures.ErdosProblems.«766»

/-!
Erdős 766(ii) for the forcing number in the 1964 formulation.
A graph one edge below the higher threshold can be extended by one edge.
In any copy found in the extension, at most one edge is absent from the
original graph, because the vertex embedding is injective on edges.
-/

open Erdos766 SimpleGraph
open scoped SimpleGraph

namespace Erdos766Forcing

lemma ef {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.2 fun _ he hd => G.not_isDiag_of_mem_edgeSet (hs he) hd

lemma sw {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hl : l ≤ G.edgeSet.ncard) : ∃ H ≤ G, H.edgeSet.ncard = l := by
  obtain ⟨s, hs, hcard⟩ := Set.exists_subset_card_eq hl
  exact ⟨fromEdgeSet s, by rwa [← edgeSet_subset_edgeSet, ef hs], by rwa [ef hs]⟩

lemma ce (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  simpa [← Set.ncard_coe_finset] using card_edgeFinset_top_eq_card_choose_two (V := Fin n)

lemma fl {n k l l' : ℕ} (hkn : k ≤ n) (hl' : l' ≤ k.choose 2)
    (hll' : l < l') : forcingNumber n k l < forcingNumber n k l' := by
  let forces (t : ℕ) : Prop := ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = t →
    ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = l' ∧ H ⊑ G
  have hc : forces (n.choose 2) := by
    intro G hG
    have : G = ⊤ := edgeSet_injective <|
      Set.eq_of_subset_of_ncard_le (edgeSet_mono le_top) (by rw [ce, hG])
    obtain ⟨H, _, hH⟩ := sw (G := (⊤ : SimpleGraph (Fin k))) (l := l') (by rwa [ce])
    exact ⟨H, hH, this ▸ isContained_top_iff.mpr ⟨Fin.castLEEmb hkn⟩⟩
  let m := forcingNumber n k l'
  have hm : m ≤ n.choose 2 := forcingNumber_le hc
  have hforce : forces m := Nat.sInf_mem (s := {t | forces t}) ⟨n.choose 2, hc⟩
  have hmpos : 0 < m := by
    by_contra! h
    obtain ⟨H, hH, hcopy⟩ := hforce ⊥ (by simp; omega)
    obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hcopy
    rw [comap_bot] at hf
    simp [le_bot_iff.mp hf] at hH
    omega
  suffices forcingNumber n k l ≤ m - 1 by omega
  apply forcingNumber_le
  intro G hG
  obtain ⟨s, hGs, hstop, hs⟩ := Set.exists_subsuperset_card_eq (edgeSet_mono (G₂ := ⊤) le_top)
    (show G.edgeSet.ncard ≤ m by omega) (by rwa [ce])
  obtain ⟨H, hH, hcopy⟩ := hforce (fromEdgeSet s) (by rwa [ef hstop])
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp hcopy
  have hcount : H.edgeSet.ncard ≤ ((fromEdgeSet s).edgeSet \ G.edgeSet).ncard + (G.comap f).edgeSet.ncard := by
    refine (Set.ncard_le_ncard_sdiff_add_ncard _ _).trans (Nat.add_le_add_right ?_ _)
    refine Set.ncard_le_ncard_of_injOn f.sym2Map ?_ f.sym2Map.injective.injOn
    intro e
    induction e using Sym2.ind with
    | _ a b => exact fun he => ⟨hf he.1, he.2⟩
  rw [Set.ncard_sdiff (edgeSet_mono (by rwa [le_fromEdgeSet_iff])), ef hstop, hs, hG, hH] at hcount
  obtain ⟨K, hK, hcard⟩ := sw (G := G.comap f) (l := l) (by omega)
  exact ⟨K, hcard, isContained_iff_exists_le_comap.mpr ⟨f, hK⟩⟩

lemma sq4 (k : ℕ) : k ^ 2 / 4 ≤ k.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
  have h := Nat.div_mul_le_self (k ^ 2) 4
  rcases k with _ | _ | k <;> simp at * ; nlinarith

end Erdos766Forcing

theorem LtsPort.P_Erdos766_erdos_766_parts_ii.ported_proof : type_of% @Erdos766.erdos_766.parts.ii := by
  intro k
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  intro l _ l' hl' hll'
  exact Erdos766Forcing.fl hn (hl'.2.trans (Erdos766Forcing.sq4 k)) hll'


open Filter
open scoped SimpleGraph

namespace Erdos766

-- Prove exactly the statement of Erdos766.erdos_766.parts.ii; do not change it.
theorem LtsPort.P_Erdos766_erdos_766_parts_ii.solution :
    ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      StrictMonoOn (forcingNumber n k) (Set.Ioc k (k ^ 2 / 4)) := by
  exact _root_.LtsPort.P_Erdos766_erdos_766_parts_ii.ported_proof

end Erdos766
