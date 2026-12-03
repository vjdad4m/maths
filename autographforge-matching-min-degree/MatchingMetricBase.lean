import Mathlib.Combinatorics.SimpleGraph.Metric

namespace MaximumMatchingAugment.MatchingMetricBase
open SimpleGraph Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def eccentricity (a : V) : ℕ := univ.sup (G.dist a)
noncomputable def radius : ℕ := sInf (Set.range (eccentricity G))
def Universal (a : V) : Prop := ∀ b,a≠b → G.Adj a b

theorem radius_le_one_of_universal {a : V} (u : Universal G a) : radius G≤1 := by
  have E : eccentricity G a≤1 := by
    unfold eccentricity
    refine Finset.sup_le ?_
    intro z _
    by_cases h : a=z
    · subst z
      simp
    · rw [dist_eq_one_iff_adj.mpr (u z h)]
  exact (Nat.sInf_le (Set.mem_range_self a)).trans E
end MaximumMatchingAugment.MatchingMetricBase
