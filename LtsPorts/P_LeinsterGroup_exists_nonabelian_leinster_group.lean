-- Declared port, not solved by the submitter.
-- Statement: LeinsterGroup.exists_nonabelian_leinster_group (google-deepmind/formal-conjectures).
-- Original proof: @unknown on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/af11237b2af7b8ee17cb12a723b824b4ea6dd080/proofs/LeinsterGroup.exists_nonabelian_leinster_group.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_LeinsterGroup_exists_nonabelian_leinster_group (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_LeinsterGroup_exists_nonabelian_leinster_group.solution; otherwise unchanged.

import FormalConjectures.Wikipedia.LeinsterGroup

/-!
# Existence of a Non-Abelian Leinster Group

We prove `LeinsterGroup.exists_nonabelian_leinster_group` using
`DihedralGroup 3 × Multiplicative (ZMod 5)` (order `30`):
1. Every subgroup splits as a direct product via `(a, b) ^ 6 = (1, b)`.
2. Normal subgroups of `DihedralGroup 3` are `⊥`, `sgn.ker` (order `3`), and `⊤`
   (by Lagrange's theorem for `N ≤ sgn.ker` and conjugacy of reflections otherwise);
   subgroups of `Multiplicative (ZMod 5)` are `⊥` and `⊤` (prime order `5`).
3. The `6` normal subgroups have pairwise distinct orders `1, 5, 3, 15, 6, 30`, summing to `60`.
-/

-- Problem: Leinster Groups — exists nonabelian leinster group
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/LeinsterGroup.lean:98 (declaration LeinsterGroup.exists_nonabelian_leinster_group)

open DihedralGroup in
open scoped Classical in
theorem LtsPort.P_LeinsterGroup_exists_nonabelian_leinster_group.ported_proof : type_of% @LeinsterGroup.exists_nonabelian_leinster_group := by
  let D := DihedralGroup 3
  let C := Multiplicative (ZMod 5)
  let T := {H : Subgroup (D × C) // H.Normal}
  refine ⟨D × C, inferInstance, inferInstance, ?_,
    fun h => absurd (congrArg Prod.fst (h (.r 1, 1) (.sr 0, 1))) (by decide)⟩
  let sgn : D →* ℤˣ := MonoidHom.mk' (fun | r _ => 1 | sr _ => -1) (by decide)
  let R := sgn.ker
  have hR : Nat.card R = 3 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ => MonoidHom.mem_ker),
      Nat.card_eq_fintype_card]
    decide
  have hC : Nat.card C = 5 := by simp [C]
  have : Fact (Nat.card C).Prime := ⟨hC ▸ Nat.prime_five⟩
  have hD (N : Subgroup D) [hN : N.Normal] : N = ⊥ ∨ N = R ∨ N = ⊤ := by
    by_cases hle : N ≤ R
    · rcases Nat.prime_three.eq_one_or_self_of_dvd _ (hR ▸ Subgroup.card_dvd_of_le hle) with h | h
      exacts [.inl (N.eq_bot_of_card_eq h), .inr (.inl (Subgroup.eq_of_le_of_card_ge hle (by omega)))]
    · obtain ⟨g, hg, hs⟩ := SetLike.not_le_iff_exists.1 hle
      refine .inr (.inr (N.eq_top_iff'.2 fun y => ?_))
      rcases (show ∀ g y : D, sgn g ≠ 1 → ∃ a : D, y = a * g * a⁻¹ ∨ y = a * g * a⁻¹ * g by decide)
        g y hs with ⟨a, rfl | rfl⟩
      exacts [hN.conj_mem _ hg _, N.mul_mem (hN.conj_mem _ hg _) hg]
  let mk (N : Subgroup D) [N.Normal] (K : Subgroup C) : T := ⟨N.prod K, inferInstance⟩
  have huniv : (Finset.univ : Finset T) =
      {mk ⊥ ⊥, mk ⊥ ⊤, mk R ⊥, mk R ⊤, mk ⊤ ⊥, mk ⊤ ⊤} := by
    ext ⟨H, hH⟩
    let N₁ := H.comap (.inl D C)
    let N₂ := H.comap (.inr D C)
    have hsplit : H = N₁.prod N₂ := by
      ext ⟨a, b⟩
      refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => by simpa using H.mul_mem ha hb⟩
      have hb : ((1 : D), b) ∈ H :=
        (show ∀ x : D × C, x ^ 6 = (1, x.2) by decide) (a, b) ▸ H.pow_mem h 6
      exact ⟨by simpa [N₁] using H.mul_mem h (H.inv_mem hb), hb⟩
    rcases hD N₁ with h1 | h1 | h1 <;>
      rcases N₂.eq_bot_or_eq_top_of_prime_card with h2 | h2 <;>
      simp [T, Subtype.ext_iff, mk, hsplit, h1, h2]
  have hcard (N : Subgroup D) [N.Normal] (K : Subgroup C) :
      Nat.card (mk N K).1 = Nat.card N * Nat.card K := by
    rw [Nat.card_congr (N.prodEquiv K).toEquiv, Nat.card_prod]
  have hns {x : T} {t : Finset T} (h : ∀ y ∈ t, Nat.card x.1 ≠ Nat.card y.1) : x ∉ t :=
    fun hx => h _ hx rfl
  unfold LeinsterGroup.IsLeinster
  rw [huniv, ← Nat.card_eq_fintype_card, Nat.card_prod]
  repeat rw [Finset.sum_insert (hns (by simp [-Nat.card_eq_fintype_card, hcard, hR, hC, D, nat_card]))]
  simp [-Nat.card_eq_fintype_card, hcard, hR, hC, D, nat_card]


namespace LeinsterGroup

-- Prove exactly the statement of LeinsterGroup.exists_nonabelian_leinster_group; do not change it.
theorem LtsPort.P_LeinsterGroup_exists_nonabelian_leinster_group.solution :
    ∃ G : Type, ∃ (_ : Group G) (_ : Fintype G),
      IsLeinster G ∧ ¬ ∀ (a b : G), a * b = b * a := by
  exact _root_.LtsPort.P_LeinsterGroup_exists_nonabelian_leinster_group.ported_proof

end LeinsterGroup
