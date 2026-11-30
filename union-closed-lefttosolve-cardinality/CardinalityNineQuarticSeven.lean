import CardinalityNineNoPentics

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If there are no five-sets, two distinct four-sets in a seven-set have
omitted triples sharing at most one point. -/
theorem quartic_omissions_overlap_le_one
    (F : Finset (Finset V)) (S A B : Finset V) (s7 : S.card = 7)
    (hA : A ∈ F) (hB : B ∈ F) (a4 : A.card = 4) (b4 : B.card = 4)
    (aS : A ⊆ S) (bS : B ⊆ S) (ne : A ≠ B)
    (hu : ∀ C ∈ F, ∀ D ∈ F, C ∪ D ∈ F)
    (nf : ∀ C ∈ F, C.card ≠ 5) :
    ((S \ A) ∩ (S \ B)).card ≤ 1 := by
  have ub := union_subset aS bS
  have no := nf _ (hu _ hA _ hB)
  have gt : 4 < (A ∪ B).card := by
    by_contra! h
    have ea : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
    have eb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
    exact ne (ea.trans eb.symm)
  have e : (S \ A) ∩ (S \ B) = S \ (A ∪ B) := by ext x; simp; tauto
  rw [e,card_sdiff_of_subset ub,s7]
  omega

/-- The omitted triples in rank seven contribute disjoint two-subsets,
giving at most seven family quartics in any given seven-set. -/
theorem quartics_in_seven_without_pentics_le_seven
    (F : Finset (Finset V)) (S : Finset V) (s7 : S.card = 7)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nf : ∀ A ∈ F, A.card ≠ 5) :
    (F.filter (fun A => A.card = 4 ∧ A ⊆ S)).card ≤ 7 := by
  classical
  let Q := F.filter (fun A => A.card = 4 ∧ A ⊆ S)
  let pair (A : Finset V) := (S \ A).powersetCard 2
  have bits (A : Finset V) (hA : A ∈ Q) : A ∈ F ∧ A.card = 4 ∧ A ⊆ S := mem_filter.mp hA
  have all : Q.biUnion pair ⊆ S.powersetCard 2 := by
    intro X hX
    obtain ⟨A,_,x⟩ := mem_biUnion.mp hX
    obtain ⟨ss,c⟩ := mem_powersetCard.mp x
    exact mem_powersetCard.mpr ⟨ss.trans sdiff_subset,c⟩
  have d : ((↑Q : Set (Finset V))).PairwiseDisjoint pair := by
    intro A hA B hB ne
    obtain ⟨aF,a4,aS⟩ := bits A hA
    obtain ⟨bF,b4,bS⟩ := bits B hB
    have up := quartic_omissions_overlap_le_one F S A B s7 aF bF a4 b4 aS bS ne hu nf
    apply Finset.disjoint_left.mpr
    intro X xa xb
    obtain ⟨xl,x2⟩ := mem_powersetCard.mp xa
    obtain ⟨xr,_⟩ := mem_powersetCard.mp xb
    have := card_le_card (subset_inter xl xr)
    omega
  have q := card_le_card all
  rw [card_powersetCard,s7,card_biUnion d] at q
  have c : (∑ A ∈ Q, (pair A).card) = Q.card*3 := by
    have eq (A : Finset V) (hA : A ∈ Q) : (pair A).card = 3 := by
      obtain ⟨_,a4,aS⟩ := bits A hA
      unfold pair
      rw [card_powersetCard,card_sdiff_of_subset aS,s7,a4]
      rfl
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    rfl
  rw [c] at q
  change Q.card*3 ≤ 21 at q
  change Q.card ≤ 7
  omega

/-- The ordered pairs of quartics whose union is a given seven-set
are injective by their first member. With no pentics, two different
second omissions cannot fit in the same four points. -/
theorem quartic_seven_union_fibre_le_seven
    (F : Finset (Finset V)) (S : Finset V) (s7 : S.card = 7)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (nf : ∀ A ∈ F, A.card ≠ 5) :
    let Q := F.filter (fun A => A.card = 4)
    (Q.offDiag.filter (fun p => p.1 ∪ p.2 = S)).card ≤ 7 := by
  classical
  let Q := F.filter (fun A => A.card = 4)
  let P := Q.offDiag.filter (fun p => p.1 ∪ p.2 = S)
  let X := F.filter (fun A => A.card = 4 ∧ A ⊆ S)
  have form (p : Finset V × Finset V) (hp : p ∈ P) :
      p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ∪ p.2 = S := by
    obtain ⟨h,e⟩ := mem_filter.mp hp
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp h
    obtain ⟨fa,a4⟩ := mem_filter.mp ha
    obtain ⟨fb,b4⟩ := mem_filter.mp hb
    exact ⟨mem_filter.mpr ⟨fa,a4,e ▸ subset_union_left⟩,
      mem_filter.mpr ⟨fb,b4,e ▸ subset_union_right⟩,e⟩
  have inj : (P.image Prod.fst).card = P.card := by
    apply card_image_of_injOn
    intro p hp q hq e
    obtain ⟨p1,p2,pu⟩ := form p hp
    obtain ⟨q1,q2,qu⟩ := form q hq
    obtain ⟨pb,b4,bs⟩ := mem_filter.mp p2
    obtain ⟨qc,c4,cs⟩ := mem_filter.mp q2
    have a4 := (mem_filter.mp p1).2.1
    apply Prod.ext e
    by_contra ne
    have xb : S \ p.2 ⊆ p.1 := by
      intro x hx
      exact (mem_union.mp (pu.symm ▸ (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
    have xc : S \ q.2 ⊆ p.1 := by
      intro x hx
      have t := (mem_union.mp (qu.symm ▸ (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
      exact e.symm ▸ t
    have cap := card_le_card (union_subset xb xc)
    have hb3 := card_sdiff_of_subset bs
    have hc3 := card_sdiff_of_subset cs
    have b := card_union_add_card_inter (S \ p.2) (S \ q.2)
    have overlap := quartic_omissions_overlap_le_one F S p.2 q.2 s7 pb qc b4 c4 bs cs ne hu nf
    omega
  have seq : P.image Prod.fst ⊆ X := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (form p hp).1
  have cc := card_le_card seq
  rw [inj] at cc
  exact cc.trans (quartics_in_seven_without_pentics_le_seven F S s7 hu nf)

#print axioms quartic_seven_union_fibre_le_seven
end UnionClosedBoundary
