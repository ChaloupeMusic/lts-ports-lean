-- Declared port, not solved by the submitter.
-- Statement: Erdos962.erdos_962.variants.tao_upper_bound (google-deepmind/formal-conjectures).
-- Original proof: @unknown on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/5f78e158f605a74db94fef71a8b123f325e5de77/proofs/Erdos962.erdos_962.variants.tao_upper_bound.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_Erdos962_erdos_962_variants_tao_upper_bound (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_Erdos962_erdos_962_variants_tao_upper_bound.solution; otherwise unchanged.

import FormalConjectures.ErdosProblems.«962»

/-!
# A square-root bound for Erdős 962

If m < k², the first multiple of k strictly above m has the form kq with
1 ≤ q ≤ k. It belongs to the interval from m+1 to m+k, yet every prime
factor divides k or q and is consequently at most k.
-/

theorem LtsPort.P_Erdos962_erdos_962_variants_tao_upper_bound.ported_proof : type_of% @Erdos962.erdos_962.variants.tao_upper_bound := by
  classical
  refine ⟨fun _ => 0, fun δ hδ => .of_forall fun _ => by simpa using hδ, .of_forall fun n => ?_⟩
  simp only [add_zero, one_mul]
  apply Real.le_sqrt_of_sq_le
  obtain ⟨m, hmn, hall⟩ : Erdos962.Erdos962Prop n (Erdos962.k n) :=
    Nat.findGreatest_spec (Nat.zero_le n) (⟨0, n.zero_le, by simp⟩ : Erdos962.Erdos962Prop n 0)
  generalize Erdos962.k n = k at *
  norm_cast
  by_contra! hs
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hs
  have hq : m / k < k := (Nat.div_lt_iff_lt_mul hk).2 (by nlinarith)
  have := Nat.mod_lt m hk
  have := Nat.mod_add_div m k
  obtain ⟨p, hp, hpk, hdiv⟩ := hall (k - m % k) ⟨by omega, by omega⟩
  rw [show m + (k - m % k) = k * (m / k + 1) by rw [Nat.mul_add]; omega] at hdiv
  exact hpk.not_ge ((hp.dvd_mul.1 hdiv).elim (Nat.le_of_dvd hk) fun h => (Nat.le_of_dvd (Nat.succ_pos _) h).trans hq)


open Filter Real

namespace Erdos962

-- Prove exactly the statement of Erdos962.erdos_962.variants.tao_upper_bound; do not change it.
theorem LtsPort.P_Erdos962_erdos_962_variants_tao_upper_bound.solution :
    ∃ ε : ℕ → ℝ,
      (∀ δ > 0, ∀ᶠ n in atTop, |ε n| < δ) ∧
      ∀ᶠ n : ℕ in atTop,
          (k n : ℝ) ≤ (1 + ε n) * sqrt n := by
  exact _root_.LtsPort.P_Erdos962_erdos_962_variants_tao_upper_bound.ported_proof

end Erdos962
