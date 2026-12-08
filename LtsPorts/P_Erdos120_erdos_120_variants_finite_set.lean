-- Declared port, not solved by the submitter.
-- Statement: Erdos120.erdos_120.variants.finite_set (google-deepmind/formal-conjectures).
-- Original proof: @unknown on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/128502b833953268c01c0f587bcda4454eb03dd5/proofs/Erdos120.erdos_120.variants.finite_set.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_Erdos120_erdos_120_variants_finite_set (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_Erdos120_erdos_120_variants_finite_set.solution; otherwise unchanged.

import FormalConjectures.ErdosProblems.«120»

open Set MeasureTheory Filter
open scoped Topology Pointwise

theorem LtsPort.P_Erdos120_erdos_120_variants_finite_set.ported_proof : type_of% @Erdos120.erdos_120.variants.finite_set := by
  rintro A h ⟨E, hE, hpos, havoid⟩
  lift A to Finset ℝ using h
  obtain ⟨K, hKE, hK, hKpos⟩ := hE.exists_lt_isCompact hpos
  have h0 : Tendsto (fun a : ℝ => ∑ x ∈ A, volume (((a * x) +ᵥ K) \ K)) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum A fun x _ =>
      (tendsto_measure_vadd_sdiff_isCompact_isClosed hK hK.isClosed).comp
        (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const x)
  obtain ⟨a, hsum, ha⟩ := (((h0.eventually_lt_const hKpos).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  refine hsum.not_ge ((le_trans (measure_mono fun b hb => ?_)
    (measure_biUnion_finset_le A fun x => -(a * x) +ᵥ (((a * x) +ᵥ K) \ K))).trans_eq ?_)
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxE⟩ := not_subset.mp (havoid a b ha)
    exact mem_iUnion₂.mpr ⟨x, hx, a * x + b,
      ⟨⟨b, hb, rfl⟩, (hxE <| hKE ·)⟩, neg_add_cancel_left _ _⟩
  · simp [measure_vadd]

theorem LtsPort.P_Erdos120_erdos_120_variants_finite_set.solution : type_of% @Erdos120.erdos_120.variants.finite_set := @_root_.LtsPort.P_Erdos120_erdos_120_variants_finite_set.ported_proof
