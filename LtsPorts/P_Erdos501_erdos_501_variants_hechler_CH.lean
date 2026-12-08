-- Declared port, not solved by the submitter.
-- Statement: Erdos501.erdos_501.variants.hechler_CH (google-deepmind/formal-conjectures).
-- Original proof: @unknown on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/c983386c329e146204cc34634595e3b3a887eddd/proofs/Erdos501.erdos_501.variants.hechler_CH.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_Erdos501_erdos_501_variants_hechler_CH (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_Erdos501_erdos_501_variants_hechler_CH.solution; otherwise unchanged.

import FormalConjectures.ErdosProblems.«501»

/-! Hechler's counterexample uses a well-order of the reals with countable initial segments. -/

open Set MeasureTheory
open scoped Cardinal ENNReal

theorem LtsPort.P_Erdos501_erdos_501_variants_hechler_CH.ported_proof : type_of% @Erdos501.erdos_501.variants.hechler_CH := by
  classical
  intro hCH
  let α := (ℵ₁ : Cardinal).ord.ToType
  have hcard : #ℝ = #α := by
    rw [Cardinal.mk_real, Cardinal.mk_toType, Cardinal.card_ord]
    exact (Cardinal.lift_inj.mp
      (by simpa only [Cardinal.lift_aleph, Ordinal.lift_one, Cardinal.lift_continuum] using hCH)).symm
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let lvl (x : ℝ) : ℕ := ⌈|x|⌉₊
  refine ⟨fun x => {y | e y < e x ∧ lvl y ≤ lvl x}, fun x => ?_, fun x => ?_, fun ⟨X, hX, hInd⟩ => ?_⟩
  · refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).2 ⟨(lvl x : ℝ), fun y hy => ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (Nat.le_ceil |y|).trans (by exact_mod_cast hy.2)
  · have hiio : (Iio (e x)).Countable :=
      Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lt_aleph_one_iff.1
        (by simpa [α, Cardinal.mk_toType] using Cardinal.mk_Iio_lt (e x) (by simp [α])))
    change volume _ < 1
    rw [((hiio.preimage e.injective).mono fun _ h => h.1).measure_zero volume]; norm_num
  · have hdec {x y} (hx : x ∈ X) (hy : y ∈ X) (hxy : e x < e y) : lvl y < lvl x :=
      lt_of_not_ge fun hle => hInd hx hy (fun h => hxy.ne (congrArg e h)) ⟨hxy, hle⟩
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hmin⟩ := (wellFounded_lt (α := α)).has_min (e '' X) (hX.nonempty.image e)
    have hmaps : MapsTo lvl X (Iic (lvl x₀)) := fun x hx => by
      by_cases h : x = x₀
      · subst x; exact Set.mem_Iic.2 le_rfl
      · exact (hdec hx₀ hx (lt_of_le_of_ne (le_of_not_gt (hmin _ (mem_image_of_mem e hx)))
          fun h' => h (e.injective h').symm)).le
    have hinj : InjOn lvl X := fun x hx y hy hxy => by_contra fun hne =>
      (lt_or_gt_of_ne fun h => hne (e.injective h)).elim
        (fun h => (hdec hx hy h).ne hxy.symm) (fun h => (hdec hy hx h).ne hxy)
    exact hX (Set.Finite.of_injOn hmaps hinj (Set.finite_Iic (lvl x₀)))


open Set MeasureTheory
open scoped Cardinal ENNReal

namespace Erdos501

-- Prove exactly the statement of Erdos501.erdos_501.variants.hechler_CH; do not change it.
theorem LtsPort.P_Erdos501_erdos_501_variants_hechler_CH.solution :
    (ℵ₁ = 𝔠) →
    ∃ (A : ℝ → Set ℝ),
      (∀ x, Bornology.IsBounded (A x)) ∧
      (∀ x, volume.toOuterMeasure (A x) < 1) ∧
      ¬ ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise (fun x y => x ∉ A y) := by
  exact _root_.LtsPort.P_Erdos501_erdos_501_variants_hechler_CH.ported_proof

end Erdos501
