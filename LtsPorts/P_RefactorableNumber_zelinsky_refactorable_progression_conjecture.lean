-- Declared port, not solved by the submitter.
-- Statement: RefactorableNumber.zelinsky_refactorable_progression_conjecture (google-deepmind/formal-conjectures).
-- Original proof: @mjsechrest2 on Left to Solve, https://github.com/lefttosolve2/open-math-agents/blob/424119cca6bcfb8e882a325a81c69b4d9151e761/proofs/RefactorableNumber.zelinsky_refactorable_progression_conjecture.lean
-- Licence: Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Changes: names starting with OMA are renamed to LtsPort.P_RefactorableNumber_zelinsky_refactorable_progression_conjecture (so that all files can be imported together), and the isitsolved template theorem solution is renamed LtsPort.P_RefactorableNumber_zelinsky_refactorable_progression_conjecture.solution; otherwise unchanged.

import FormalConjectures.Wikipedia.RefactorableNumber

-- Credit: @mjsechrest2
theorem LtsPort.P_RefactorableNumber_zelinsky_refactorable_progression_conjecture.ported_proof : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture := by
  rintro m n hm ⟨h0, hd⟩
  obtain ⟨p, hp, hg, hq⟩ := Nat.exists_prime_gt_modEq_one n (by omega : m ≠ 0)
  have h1 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hd2 := dvd_pow_self p h1
  refine ⟨_, lt_mul_of_one_lt_right h0 (Nat.one_lt_pow h1 hp.one_lt), ⟨mul_pos h0 (pow_pos hp.pos _), ?_⟩, ?_⟩
  · rw [((hp.coprime_iff_not_dvd.mpr fun h => hg.not_ge (Nat.le_of_dvd h0 h)).symm.pow_right _).card_divisors_mul,
      Nat.divisors_prime_pow hp]
    simpa [Nat.sub_add_cancel hp.pos] using Nat.mul_dvd_mul hd hd2
  · simpa using (hq.pow (p - 1)).mul_left n


namespace RefactorableNumber

-- Prove exactly the statement of RefactorableNumber.zelinsky_refactorable_progression_conjecture; do not change it.
theorem LtsPort.P_RefactorableNumber_zelinsky_refactorable_progression_conjecture.solution :
    ∀ m n₀ : ℕ, 1 ≤ m → n₀.IsRefactorable →
      ∃ n : ℕ, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m] := by
  exact _root_.LtsPort.P_RefactorableNumber_zelinsky_refactorable_progression_conjecture.ported_proof

end RefactorableNumber
