import CardinalityInsideSixNoFiveCaps

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Without a five-set inside a six-set, the rank-four credit offsets
every rank-three deficit beyond two triples. -/
theorem six_inside_no_five_triple_credit
    (F : Finset (Finset V)) (D : Finset V) (hd : D.card=6)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hno : ∀ A∈F, A⊆D → A.card≠5) :
    3*(F.filter (fun A => A⊆D ∧ A.card=3)).card ≤
      6 + 6*(F.filter (fun A => A⊆D ∧ A.card=4)).card := by
  classical
  let T := F.filter (fun A => A⊆D ∧ A.card=3)
  let Q := F.filter (fun A => A⊆D ∧ A.card=4)
  change 3*T.card≤6+6*Q.card
  obtain ⟨cap,_⟩ := six_inside_no_five_triple_quad_caps F D hd hu hno
  change T.card≤4 at cap
  by_cases crowded : 2<T.card
  swap
  · omega
  have haveQ : 1≤Q.card := by
    by_contra! q
    have too : 1<T.card := by omega
    obtain ⟨A,aT,_B,_bT,_ne⟩ := one_lt_card.mp too
    obtain ⟨aF,aD,a3⟩ := mem_filter.mp aT
    have except (B : Finset V) (bT : B∈T) (ne : B≠A) : B=D \ A := by
      obtain ⟨bF,bD,b3⟩ := mem_filter.mp bT
      have wF := hu _ aF _ bF
      have wD := union_subset aD bD
      have lim := card_le_card wD
      have neq3 : 3<(A∪B).card := by
        by_contra! h
        have eA : A=A∪B := eq_of_subset_of_card_le subset_union_left (by omega)
        have eB : B=A∪B := eq_of_subset_of_card_le subset_union_right (by omega)
        exact ne (eB.trans eA.symm)
      have neq4 : (A∪B).card≠4 := by
        intro ar
        have hit : A∪B∈Q := mem_filter.mpr ⟨wF,wD,ar⟩
        have pos := card_pos.mpr ⟨A∪B,hit⟩
        omega
      have neq5 := hno _ wF wD
      have w6 : (A∪B).card=6 := by omega
      have eq := card_union_add_card_inter A B
      have dis : A∩B=∅ := card_eq_zero.mp (by omega)
      have sub : B⊆D \ A := by
        intro x xb
        refine mem_sdiff.mpr ⟨bD xb,?_⟩
        intro xa
        have e := mem_inter.mpr ⟨xa,xb⟩
        rw [dis] at e
        exact notMem_empty _ e
      exact eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset aD,hd,b3,a3])
    have two : T⊆{A,D\A} := by
      intro B bT
      by_cases e : B=A
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (except B bT e)))
    have lim := card_le_card two
    have bound : ({A,D\A} : Finset (Finset V)).card≤2 := card_insert_le _ _
    omega
  omega

#print axioms six_inside_no_five_triple_credit
end UnionClosedBoundary
