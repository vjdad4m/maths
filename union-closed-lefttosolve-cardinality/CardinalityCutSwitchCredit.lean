import CardinalityCutLowerWitnessGeneric

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Cost of replacing one point by another: only members containing
the old point but not the new one can reduce its score. -/
def switchCost (F : Finset (Finset V)) (x y : V) : ℤ :=
  ∑ A∈F.filter (fun A => x∈A ∧ y∉A), (2*(A.card:ℤ)+1)

theorem score_le_score_add_switchCost (F : Finset (Finset V)) (x y : V) :
    score F x ≤ score F y + switchCost F x y := by
  classical
  unfold score switchCost
  rw [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro A _
  by_cases hx : x∈A <;> by_cases hy : y∈A <;> simp [contribution,hx,hy]
  all_goals omega

/-- Lift a solved deletion even if the original lower witness has a
negative upper score. Another point may replace it when its upper
score covers the precise cost of that switch among lower members. -/
theorem cardinalityWeighted_cut_switch_credit
    (F : Finset (Finset V)) (U : Finset V) (z : V)
    (htop : U∈F) (zU : z∈U)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤(U.erase z).card →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card)
    (carry : ∀ x∈U.erase z, ∃ y : V,
      switchCost (F.filter (fun A => z∉A)) x y ≤ score (F.filter (fun A => z∈A)) y) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  by_contra! fail
  have neg (y : V) : score F y<0 :=
    lt_of_not_ge (fun h => (not_le_of_gt (fail y)) ((score_nonneg_iff F y).mp h))
  obtain ⟨x,xU,xscore,_⟩ := cardinalityWeighted_locate_lower_witness F U z zU htop hsub hu neg small
  obtain ⟨y,credit⟩ := carry x xU
  have w := score_le_score_add_switchCost (F.filter (fun A => z∉A)) x y
  have eq : score (F.filter (fun A => z∉A)) y + score (F.filter (fun A => z∈A)) y = score F y := by
    simpa only [score,not_not] using sum_filter_add_sum_filter_not F (fun A => z∉A) (contribution y)
  have hn := neg y
  all_goals omega

#print axioms score_le_score_add_switchCost
#print axioms cardinalityWeighted_cut_switch_credit
end UnionClosedBoundary
