import CardinalityBlockFiberCredit
import CardinalityTripleFiberDeficit
import CardinalityTripleFiberTwoPairs
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If the family contains two coatoms obtained by deleting points of a
member triple, its full complementary member cannot cause a score deficit.
Only proper subsets of that complement can supply negative credit. -/
theorem score_triple_add_proper_disjoint_credit
    (F : Finset (Finset V)) (U : Finset V) (x y z : V)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (xU : x∈U) (yU : y∈U) (zU : z∈U)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (eraseY : U.erase y∈F) (eraseZ : U.erase z∈F) :
    0≤score F x+score F y+score F z+
      ∑ A∈F.filter (fun A => Disjoint A ({x,y,z}:Finset V)),
        if A=U\({x,y,z}:Finset V) then 0 else ((A.card-1:ℕ):ℤ) := by
  classical
  let K : Finset V := {x,y,z}
  let p : Fin 3 → V := fun i => if i=0 then x else if i=1 then y else z
  let blocks : Fin 3 → Finset V := fun i => {p i}
  have key : (univ.biUnion blocks)=K := by
    ext w
    simp only [K,mem_biUnion,mem_univ,true_and,mem_insert,mem_singleton]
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
  have good := sum_score_blocks_add_disjoint_credit_with_traces F blocks p
    (fun i => by simp [blocks])
    (by
      intro i j ne
      fin_cases i <;> fin_cases j <;>
        simp_all [blocks,p,Finset.disjoint_singleton_left,xy.symm,xz.symm,yz.symm])
    (by
      intro A _ i w wm
      obtain rfl : w=p i := mem_singleton.mp wm
      rfl)
    (key.symm ▸ top) hu (fun A => if A=U\K then 0 else ((A.card-1:ℕ):ℤ)) ?_
  · simpa [key,K,p,Fin.sum_univ_three] using good
  intro R H _ t closed trace _
  by_cases large : R=U\K
  · have yp : ({0,2}:Finset (Fin 3))∈H := by
      have e : U.erase y \ univ.biUnion blocks=R := by
        rw [key,large]
        ext w
        simp only [K,mem_sdiff,mem_erase,mem_insert,mem_singleton]
        tauto
      have a := trace _ eraseY e
      have eq : (univ.filter (fun i => p i∈U.erase y)) = ({0,2}:Finset (Fin 3)) := by
        ext i
        fin_cases i <;> simp [p,xU,zU,xy,yz.symm]
      rwa [eq] at a
    have zp : ({0,1}:Finset (Fin 3))∈H := by
      have e : U.erase z \ univ.biUnion blocks=R := by
        rw [key,large]
        ext w
        simp only [K,mem_sdiff,mem_erase,mem_insert,mem_singleton]
        tauto
      have a := trace _ eraseZ e
      have eq : (univ.filter (fun i => p i∈U.erase z)) = ({0,1}:Finset (Fin 3)) := by
        ext i
        fin_cases i <;> simp [p,xU,yU,xz,yz]
      rwa [eq] at a
    have two : 2≤(H.filter (fun A => A.card=2)).card := by
      have incl : ({{0,2},{0,1}}:Finset (Finset (Fin 3)))⊆H.filter (fun A => A.card=2) := by
        intro A am
        rcases mem_insert.mp am with rfl|am
        · exact mem_filter.mpr ⟨yp,by decide⟩
        · obtain rfl : A={0,1} := mem_singleton.mp am
          exact mem_filter.mpr ⟨zp,by decide⟩
      exact (show ({{0,2},{0,1}}:Finset (Finset (Fin 3))).card=2 by decide) ▸ card_le_card incl
    simpa [large,blocks] using singleton_three_fiber_two_pairs R.card H t closed two
  · simpa [large,blocks] using singleton_three_fiber_deficit R.card H t closed

/-- The whole complement of a triple may be present without spoiling
the witness, provided two of the coatom pair extensions are present
and every other disjoint member has size at most one. -/
theorem cardinalityWeighted_triple_two_coatoms
    (F : Finset (Finset V)) (U : Finset V) (x y z : V)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (xU : x∈U) (yU : y∈U) (zU : z∈U)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (eraseY : U.erase y∈F) (eraseZ : U.erase z∈F)
    (small : ∀ A∈F, Disjoint A ({x,y,z}:Finset V) →
      A=U\({x,y,z}:Finset V) ∨ A.card≤1) :
    ∃ w∈({x,y,z}:Finset V), (∑ A∈F.filter (fun A => w∉A), (A.card+1))≤
    ∑ A∈F.filter (fun A => w∈A), A.card := by
  classical
  have good := score_triple_add_proper_disjoint_credit F U x y z xy xz yz
    xU yU zU top hu eraseY eraseZ
  have zsum : (∑ A∈F.filter (fun A => Disjoint A ({x,y,z}:Finset V)),
      if A=U\({x,y,z}:Finset V) then 0 else ((A.card-1:ℕ):ℤ))=0 := by
    apply sum_eq_zero
    intro A h
    obtain ⟨aF,aD⟩ := mem_filter.mp h
    rcases small A aF aD with e|c
    · simp [e]
    · simp [Nat.sub_eq_zero_of_le c]
  rw [zsum] at good
  by_cases a : 0≤score F x
  · exact ⟨x,by simp,(score_nonneg_iff F x).mp a⟩
  by_cases b : 0≤score F y
  · exact ⟨y,by simp,(score_nonneg_iff F y).mp b⟩
  exact ⟨z,by simp,(score_nonneg_iff F z).mp (by omega)⟩

#print axioms score_triple_add_proper_disjoint_credit
#print axioms cardinalityWeighted_triple_two_coatoms
end UnionClosedBoundary
