import CardinalityTripleFiberDeficit
import CardinalityBlockFiberCredit
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The combined deficit on the three points of a member is at most
the aggregate `|A|-1` across members disjoint from that triple. -/
theorem score_triple_add_disjoint_credit
    (F : Finset (Finset V)) (x y z : V) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F) :
    0≤score F x+score F y+score F z+
        ∑ A∈F.filter (fun A => Disjoint A ({x,y,z}:Finset V)), ((A.card-1:ℕ):ℤ) := by
  classical
  let p : Fin 3 → V := fun i => if i=0 then x else if i=1 then y else z
  let blocks : Fin 3 → Finset V := fun i => {p i}
  have key : (univ.biUnion blocks)=({x,y,z}:Finset V) := by
    ext w
    simp only [mem_biUnion,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,h⟩
      fin_cases i
      · exact Or.inl (by simpa [blocks,p] using h)
      · exact Or.inr (Or.inl (by simpa [blocks,p] using h))
      · exact Or.inr (Or.inr (by simpa [blocks,p] using h))
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,by simp [blocks,p]⟩
      · exact ⟨1,by simp [blocks,p]⟩
      · exact ⟨2,by simp [blocks,p]⟩
  have good := sum_score_blocks_add_disjoint_credit F blocks p
    (fun i => by simp [blocks])
    (by
      intro i j ne
      fin_cases i <;> fin_cases j <;>
        simp_all [blocks,p,Finset.disjoint_singleton_left,xy.symm,xz.symm,yz.symm])
    (by
      intro A _ i w wm
      obtain rfl : w=p i := mem_singleton.mp wm
      rfl)
    (key.symm ▸ top) hu (fun A => ((A.card-1:ℕ):ℤ))
    (by intro R H t closed; simpa [blocks] using singleton_three_fiber_deficit R.card H t closed)
  simpa [key,p,Fin.sum_univ_three] using good

/-- If no member of size at least two is disjoint from a member triple,
one of its three points satisfies the weighted inequality. -/
theorem cardinalityWeighted_triple_meets_large
    (F : Finset (Finset V)) (x y z : V) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hit : ∀ A∈F, Disjoint A ({x,y,z}:Finset V) → A.card≤1) :
    ∃ w∈({x,y,z}:Finset V), (∑ A∈F.filter (fun A => w∉A), (A.card+1))≤
    ∑ A∈F.filter (fun A => w∈A), A.card := by
  classical
  have good := score_triple_add_disjoint_credit F x y z xy xz yz top hu
  have zsum : (∑ A∈F.filter (fun A => Disjoint A ({x,y,z}:Finset V)), ((A.card-1:ℕ):ℤ))=0 := by
    apply sum_eq_zero
    intro A h
    obtain ⟨mem,disj⟩ := mem_filter.mp h
    simp [Nat.sub_eq_zero_of_le (hit A mem disj)]
  rw [zsum] at good
  by_cases a : 0≤score F x
  · exact ⟨x,by simp,(score_nonneg_iff F x).mp a⟩
  by_cases b : 0≤score F y
  · exact ⟨y,by simp,(score_nonneg_iff F y).mp b⟩
  exact ⟨z,by simp,(score_nonneg_iff F z).mp (by omega)⟩

#print axioms score_triple_add_disjoint_credit
#print axioms cardinalityWeighted_triple_meets_large
end UnionClosedBoundary
