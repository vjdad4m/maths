import CardinalityGraphUniformMoments
import Mathlib.Data.Fintype.Powerset

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

abbrev DoubleStarVertex := Bool ⊕ (Bool × Fin 4)
abbrev DoubleStarEdge := Unit ⊕ (Bool × Fin 4)

def doubleStarEnds : DoubleStarEdge→Finset DoubleStarVertex
  | Sum.inl _ => {Sum.inl false,Sum.inl true}
  | Sum.inr p => {Sum.inl p.1,Sum.inr p}

def doubleStarBridge : DoubleStarEdge := Sum.inl ()

def doubleStarShape : Finset (Finset DoubleStarEdge) :=
  univ.filter (fun A =>
    doubleStarBridge∉A ∨ (∀ i : Fin 4,Sum.inr (false,i)∈A) ∨
      (∀ i : Fin 4,Sum.inr (true,i)∈A))

@[simp] private theorem doubleStar_mem_bridge (S : Finset DoubleStarVertex) :
    doubleStarBridge∈graphOmittedEdges univ doubleStarEnds S ↔
      ¬ (Sum.inl false∈S ∧ Sum.inl true∈S) := by
  rw [doubleStarBridge,graphOmittedEdges,mem_filter]
  simp only [mem_univ,true_and,doubleStarEnds,insert_subset_iff,singleton_subset_iff]

@[simp] private theorem doubleStar_mem_arm (S : Finset DoubleStarVertex) (p : Bool × Fin 4) :
    Sum.inr p∈graphOmittedEdges univ doubleStarEnds S ↔
      ¬ (Sum.inl p.1∈S ∧ Sum.inr p∈S) := by
  rw [graphOmittedEdges,mem_filter]
  simp only [mem_univ,true_and,doubleStarEnds,insert_subset_iff,singleton_subset_iff]

private noncomputable def doubleStarSelection (A : Finset DoubleStarEdge) (L R : Prop)
    [Decidable L] [Decidable R] : Finset DoubleStarVertex := by
  classical
  exact univ.filter (fun v => match v with
    | Sum.inl false => L
    | Sum.inl true => R
    | Sum.inr p => Sum.inr p∉A)

theorem doubleStar_family_shape :
    graphDerivedFamily (univ:Finset DoubleStarEdge) doubleStarEnds
      (univ:Finset DoubleStarVertex)=doubleStarShape := by
  classical
  ext A
  constructor
  · intro h
    obtain ⟨S,_,rfl⟩ := mem_image.mp h
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases L : Sum.inl false∈S
    · by_cases R : Sum.inl true∈S
      · exact Or.inl (fun e => (doubleStar_mem_bridge S).mp e ⟨L,R⟩)
      · exact Or.inr (Or.inr (fun i => by simp [R]))
    · exact Or.inr (Or.inl (fun i => by simp [L]))
  · intro h
    obtain ⟨_,h⟩ := mem_filter.mp h
    have one (L R : Prop) [Decidable L] [Decidable R]
        (br : doubleStarBridge∈A↔¬(L∧R))
        (le : ∀ i : Fin 4, Sum.inr (false,i)∈A↔¬(L∧Sum.inr (false,i)∉A))
        (ri : ∀ i : Fin 4, Sum.inr (true,i)∈A↔¬(R∧Sum.inr (true,i)∉A)) :
        A∈graphDerivedFamily univ doubleStarEnds univ := by
      let S := doubleStarSelection A L R
      refine mem_image.mpr ⟨S,mem_powerset.mpr (subset_univ _),?_⟩
      ext u
      cases u with
      | inl e =>
        cases e
        change doubleStarBridge∈graphOmittedEdges univ doubleStarEnds S ↔ doubleStarBridge∈A
        simpa [S,doubleStarSelection] using br.symm
      | inr p =>
        obtain ⟨b,i⟩ := p
        cases b
        · simpa [S,doubleStarSelection] using (le i).symm
        · simpa [S,doubleStarSelection] using (ri i).symm
    rcases h with h|left|right
    · exact one True True (by simp [h]) (fun i => by simp) (fun i => by simp)
    · by_cases n : doubleStarBridge∈A
      · exact one False True (by simp [n]) (fun i => by simp [left i]) (fun i => by simp)
      · exact one True True (by simp [n]) (fun i => by simp) (fun i => by simp)
    · by_cases n : doubleStarBridge∈A
      · exact one True False (by simp [n]) (fun i => by simp) (fun i => by simp [right i])
      · exact one True True (by simp [n]) (fun i => by simp) (fun i => by simp)

private def doubleStarRankScore (a : ℕ) : ℤ :=
  (2*(a:ℤ)-9)*(a:ℤ)-(9-(a:ℤ))

private theorem doubleStar_weighted_value :
    (∑ A∈doubleStarShape,doubleStarRankScore A.card)=(-241:ℤ) := by decide

private theorem doubleStar_ordinary_value :
    (∑ A∈doubleStarShape,(2*(A.card:ℤ)-9))=(-105:ℤ) := by decide

/-- The equal-weight aggregate can be negative even on a simple tree.
This does not contradict the existence of a weighted witness. -/
theorem doubleStar_negative_uniform_weighted_aggregate :
    (∑ A∈graphDerivedFamily (univ:Finset DoubleStarEdge) doubleStarEnds
      (univ:Finset DoubleStarVertex),memberBlockScore univ A)=(-241:ℤ) := by
  rw [doubleStar_family_shape,←doubleStar_weighted_value]
  apply sum_congr rfl
  intro A _
  rw [graph_score_pointwise _ _ (subset_univ A)]
  norm_num [gateImbalance,doubleStarRankScore,Fintype.card_sum,Fintype.card_prod]

theorem doubleStar_negative_uniform_ordinary_aggregate :
    (∑ A∈graphDerivedFamily (univ:Finset DoubleStarEdge) doubleStarEnds
      (univ:Finset DoubleStarVertex),gateImbalance univ A)=(-105:ℤ) := by
  rw [doubleStar_family_shape,←doubleStar_ordinary_value]
  apply sum_congr rfl
  intro A _
  norm_num [gateImbalance,Fintype.card_sum,Fintype.card_prod]

#print axioms doubleStar_negative_uniform_weighted_aggregate
#print axioms doubleStar_negative_uniform_ordinary_aggregate
end UnionClosedBoundary
