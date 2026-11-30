import CardinalityOverlapCoatomWitness

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If the full outside set is absent, union closure forbids two different
sets each missing exactly one outside point. -/
theorem outside_coatom_subsingleton
    (F : Finset (Finset V)) (O : Finset V) (d : ℕ) (od : O.card=d) (hd : 0<d)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (no : O∉F) :
    ((F.filter (fun A => A⊆O ∧ A.card=d-1))).card≤1 := by
  classical
  rw [card_le_one]
  intro A a B b
  obtain ⟨af,sa,aCard⟩ := mem_filter.mp a
  obtain ⟨bf,sb,bCard⟩ := mem_filter.mp b
  by_contra! ne
  have su : A∪B⊆O := union_subset sa sb
  have nsub : ¬B⊆A := fun h => ne (eq_of_subset_of_card_le h (by omega)).symm
  have rise : A.card<(A∪B).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,?_⟩
    intro e
    exact nsub (e.symm ▸ subset_union_right)
  have full : A∪B=O := eq_of_subset_of_card_le su (by omega)
  exact no (full ▸ hu A af B bf)

/-- At both orders twelve and thirteen, a counterexample with two
overlapping triples and all coatoms needs at least five nonempty proper
disjoint members if the entire complement of the triples is absent. -/
theorem near_order_overlap_missing_complement
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V) (d : ℕ)
    (casesD : d=7 ∨ d=8) (hU : U.card=5+d)
    (sub : (univ : Finset (Fin 5)).map p⊆U) (subF : ∀ A∈F,A⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (co : ∀ x∈U,U.erase x∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card)
    (no : U\((univ : Finset (Fin 5)).map p)∉F) :
    (∃ i : Fin 5,0≤score F (p i)) ∨
      5≤(F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p) ∧ A.Nonempty)).card := by
  classical
  let K := (univ : Finset (Fin 5)).map p
  let O := U\K
  let P := F.filter (fun A => Disjoint A K ∧ A.Nonempty)
  let Q := (F.filter (fun A => Disjoint A K ∧ A.Nonempty ∧ A≠O)).filter (fun A => A.card=d-1)
  change (∃ i : Fin 5,0≤score F (p i)) ∨ 5≤P.card
  have hd : 2≤d := by omega
  have od : O.card=d := by rw [show O=U\K from rfl,card_sdiff_of_subset sub,hU]; simp
  have cc : Q.card≤1 := by
    refine (card_le_card (t := F.filter (fun A => A⊆O ∧ A.card=d-1)) ?_).trans
      (outside_coatom_subsingleton F O d od (by omega) hu no)
    intro A a
    obtain ⟨h,r⟩ := mem_filter.mp a
    obtain ⟨aF,aD,_,_⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨aF,?_,r⟩
    intro x xA
    exact mem_sdiff.mpr ⟨subF _ aF xA, fun xK => Finset.disjoint_left.mp aD xA xK⟩
  have proper : F.filter (fun A => Disjoint A K ∧ A.Nonempty ∧ A≠O)=P := by
    ext A
    simp only [P,mem_filter]
    constructor
    · rintro ⟨aF,d,n,_⟩
      exact ⟨aF,d,n⟩
    · rintro ⟨aF,d,n⟩
      exact ⟨aF,d,n,fun e => no (show O∈F from e ▸ aF)⟩
  by_cases w : ∃ i : Fin 5,0≤score F (p i)
  · exact Or.inl w
  have neg (i : Fin 5) : score F (p i)<0 := lt_of_not_ge (fun h => w ⟨i,h⟩)
  have B := overlap_all_coatoms_disjoint_rank_tradeoff F U p d hU hd sub subF left right hu co hmin neg
  change (27:ℤ)+(d:ℤ)*((d:ℤ)+4)≤4*((d:ℤ)-2)*
      ((F.filter (fun A => Disjoint A K ∧ A.Nonempty ∧ A≠O)).card:ℤ)+((d:ℤ)+8)*(Q.card:ℤ) at B
  rw [proper] at B
  refine Or.inr ?_
  rcases casesD with h|h
  · rw [h] at B
    norm_num at B
    omega
  · rw [h] at B
    norm_num at B
    omega

#print axioms outside_coatom_subsingleton
#print axioms near_order_overlap_missing_complement
end UnionClosedBoundary
