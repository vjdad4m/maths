import CardinalityOverlapCoatomRankTradeoff

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A coatom-rich family has a witness on its overlapping triples if
its proper disjoint members lack the score budget to offset them. -/
theorem cardinalityWeighted_overlap_rank_budget
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V) (d : ℕ)
    (hU : U.card=5+d) (hd : 2≤d) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (subF : ∀ A∈F,A⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card)
    (budget :
      let P := F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
        A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))
      let Q := P.filter (fun A => A.card=d-1)
      4*((d:ℤ)-2)*(P.card:ℤ)+((d:ℤ)+8)*(Q.card:ℤ) <
        (27:ℤ)+(d:ℤ)*((d:ℤ)+4)) :
    ∃ i : Fin 5, (∑ A∈F.filter (fun A => p i∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => p i∈A), A.card := by
  by_contra! neg
  have negScore (i : Fin 5) : score F (p i)<0 :=
    lt_of_not_ge (fun h => (not_le_of_gt (neg i)) ((score_nonneg_iff F (p i)).mp h))
  exact (not_lt_of_ge
    (overlap_all_coatoms_disjoint_rank_tradeoff F U p d hU hd sub subF left right hu co hmin negScore)) budget

/-- At order twelve, either the overlapping triples contain a witness
or there are at least three nonempty proper disjoint members. When
there are exactly three, all are six-element members. -/
theorem twelve_overlap_rank_frontier
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V)
    (hU : U.card=12) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (subF : ∀ A∈F,A⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) :
    let P := F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
      A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))
    (∃ i : Fin 5, 0≤score F (p i)) ∨
      (3≤P.card ∧ (P.card=3 → ∀ A∈P,A.card=6)) := by
  classical
  let P := F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
    A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))
  let Q := P.filter (fun A => A.card=6)
  change (∃ i : Fin 5, 0≤score F (p i)) ∨
      (3≤P.card ∧ (P.card=3 → ∀ A∈P,A.card=6))
  by_cases witness : ∃ i : Fin 5, 0≤score F (p i)
  · exact Or.inl witness
  have neg (i : Fin 5) : score F (p i)<0 := lt_of_not_ge (fun h => witness ⟨i,h⟩)
  have h := overlap_all_coatoms_disjoint_rank_tradeoff F U p 7 hU (by decide)
    sub subF left right hu co hmin neg
  change (104:ℤ)≤20*(P.card:ℤ)+15*(Q.card:ℤ) at h
  have qLe : Q.card≤P.card := card_le_card (filter_subset _ _)
  refine Or.inr ⟨by omega,?_⟩
  intro three
  have qEq : Q.card=P.card := by omega
  have e : Q=P := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  intro A aP
  exact (mem_filter.mp (show A∈Q by rwa [e])).2

/-- At order thirteen a failing overlapping pair needs at least four
nonempty proper disjoint members. If there are four, then at least two
must be seven-element members. -/
theorem thirteen_overlap_rank_frontier
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V)
    (hU : U.card=13) (sub : (univ : Finset (Fin 5)).map p⊆U)
    (subF : ∀ A∈F,A⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) :
    let P := F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
      A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))
    let Q := P.filter (fun A => A.card=7)
    (∃ i : Fin 5, 0≤score F (p i)) ∨
      (4≤P.card ∧ (P.card=4 → 2≤Q.card)) := by
  classical
  let P := F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧
    A.Nonempty ∧ A≠U\((univ:Finset (Fin 5)).map p))
  let Q := P.filter (fun A => A.card=7)
  change (∃ i : Fin 5, 0≤score F (p i)) ∨
    (4≤P.card ∧ (P.card=4 → 2≤Q.card))
  by_cases witness : ∃ i : Fin 5, 0≤score F (p i)
  · exact Or.inl witness
  have neg (i : Fin 5) : score F (p i)<0 := lt_of_not_ge (fun h => witness ⟨i,h⟩)
  have h := overlap_all_coatoms_disjoint_rank_tradeoff F U p 8 hU (by decide)
    sub subF left right hu co hmin neg
  change (123:ℤ)≤24*(P.card:ℤ)+16*(Q.card:ℤ) at h
  have qLe : Q.card≤P.card := card_le_card (filter_subset _ _)
  exact Or.inr ⟨by omega,by omega⟩

#print axioms cardinalityWeighted_overlap_rank_budget
#print axioms twelve_overlap_rank_frontier
#print axioms thirteen_overlap_rank_frontier
end UnionClosedBoundary
