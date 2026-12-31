import Relative
import Witness

/-!
# Supremum of the fixed-index relative error on the tetrahedron

The starting point and the admissible choices both vary. The ratio is
restricted to positive initial errors. No attainment of one is asserted.
-/

set_option autoImplicit false
noncomputable section
open FW

namespace FrankWolfe.Tetra

/-- The worst relative gap on the fixed tetrahedron is one at every index. -/
theorem relative_supremum (n : ℕ) :
    IsLUB {r : ℝ | ∃ x : ℕ → Point, Exact x ∧ 0 < q (x 0) ∧ r = q (x n) / q (x 0)} 1 := by
  have hz : q 0 = 0 := by norm_num [q,dot]
  have no : ¬ CommonTime atoms q grad 0 := by
    rintro ⟨N,deadline⟩
    apply pointwise_not_uniform.2.2
    refine ⟨N,fun x ex ↦ ?_⟩
    obtain ⟨v,t,R⟩ := (exact_iff x).mp ex
    exact ⟨N,le_rfl,deadline x v t R⟩
  constructor
  · rintro _ ⟨x,ex,pos,rfl⟩
    obtain ⟨v,t,R⟩ := (exact_iff x).mp ex
    exact (div_le_one pos).mpr (R.antitone (Nat.zero_le n))
  · intro b ub
    by_contra! bad
    obtain ⟨x,v,t,R,h₀,more,_⟩ := nearly_unchanged tetra_problem tetra_exposes
      (by norm_num) no n (le_max_right b 0) (max_lt bad zero_lt_one)
    rw [hz,sub_zero] at h₀
    rw [hz,sub_zero,sub_zero] at more
    have lt := (lt_div_iff₀ h₀).mpr more
    have le : q (x n) / q (x 0) ≤ b := ub ⟨x,(exact_iff x).mpr ⟨v,t,R⟩,h₀,rfl⟩
    exact lt.not_ge (le.trans (le_max_left _ _))

end FrankWolfe.Tetra
end
