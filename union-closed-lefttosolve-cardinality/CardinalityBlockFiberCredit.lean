import CardinalityBlockFiber

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private def anchorTag {n : ℕ} (p : Fin n → V) (A : Finset V) : Finset (Fin n) :=
  univ.filter (fun i => p i∈A)

private theorem anchorTag_union {n : ℕ} (p : Fin n → V) (A B : Finset V) :
    anchorTag p (A∪B)=anchorTag p A∪anchorTag p B := by
  ext i
  simp [anchorTag]

/-- Transport a lower bound from each fiber, charging only members
disjoint from the anchor. The parameter `cost` may use the complete
outside footprint, not just its cardinality. -/
theorem sum_score_blocks_credit_bonus
    {n : ℕ} (F : Finset (Finset V))
    (blocks : Fin n → Finset V) (p : Fin n → V)
    (representative : ∀ i, p i∈blocks i)
    (pair : ∀ i j, i≠j → Disjoint (blocks i) (blocks j))
    (tied : ∀ A∈F, ∀ i, ∀ x∈blocks i, x∈A ↔ p i∈A)
    (anchor : (univ.biUnion blocks)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (cost bonus : Finset V → ℤ)
    (fiberBound : ∀ R : Finset V, ∀ H : Finset (Finset (Fin n)),
      Disjoint R (univ.biUnion blocks) →
      (univ : Finset (Fin n))∈H →
      (∀ A∈H,∀ B∈H,A∪B∈H) →
      (∀ A∈F,A \ (univ.biUnion blocks)=R →
        (univ.filter (fun i => p i∈A))∈H) →
      (∀ Q : Finset (Fin n), Q∈H ↔ R∪Q.biUnion blocks∈F) →
      bonus R - (if (∅ : Finset (Fin n))∈H then cost R else 0) ≤
      ∑ Q∈H, blockFiberWeight (fun i => (blocks i).card) R.card Q) :
    (∑ R∈F.image (fun A => A \ univ.biUnion blocks),bonus R)≤
      (∑ i : Fin n,score F (p i))+
      ∑ A∈F.filter (fun A => Disjoint A (univ.biUnion blocks)),cost A := by
  classical
  let K : Finset V := univ.biUnion blocks
  let outside (A : Finset V) := A \ K
  let weight (A : Finset V) : ℤ := ∑ i : Fin n, contribution (p i) A
  have blockSub (i : Fin n) : blocks i⊆K := by
    intro x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have decomp (A : Finset V) (aF : A∈F) : A=outside A∪(anchorTag p A).biUnion blocks := by
    ext x
    constructor
    · intro xA
      by_cases xK : x∈K
      · obtain ⟨i,_,hx⟩ := mem_biUnion.mp xK
        exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr
          ⟨mem_univ _,(tied A aF i x hx).mp xA⟩,hx⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨xA,xK⟩)
    · intro h
      rcases mem_union.mp h with h|h
      · exact (mem_sdiff.mp h).1
      · obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
        exact (tied A aF i x hx).mpr (mem_filter.mp hi).2
  have card_eq (A : Finset V) (aF : A∈F) :
      A.card=(outside A).card+∑ i∈anchorTag p A,(blocks i).card := by
    have d : Disjoint (outside A) ((anchorTag p A).biUnion blocks) := by
      apply Finset.disjoint_left.mpr
      intro x xO xB
      obtain ⟨i,_,xi⟩ := mem_biUnion.mp xB
      exact (mem_sdiff.mp xO).2 (blockSub i xi)
    calc
      A.card = (outside A∪(anchorTag p A).biUnion blocks).card := congrArg card (decomp A aF)
      _ = _ := by
        rw [card_union_of_disjoint d,card_biUnion]
        intro i _ j _ ij
        exact pair i j ij
  have weight_eq (A : Finset V) (aF : A∈F) :
      weight A=blockFiberWeight (fun i => (blocks i).card) (outside A).card (anchorTag p A) := by
    unfold weight blockFiberWeight
    rw [←card_eq A aF]
    apply sum_congr rfl
    intro i _
    by_cases h : p i∈A
    · simp [contribution,anchorTag,h]
    · simp [contribution,anchorTag,h]
      omega
  have outUnion (A B : Finset V) : outside (A∪B)=outside A∪outside B := by
    ext x
    simp only [outside,mem_sdiff,mem_union]
    tauto
  have outK : outside K=∅ := by simp [outside]
  have slice (R : Finset V) (rI : R∈F.image outside) :
      bonus R - (if R∈F then cost R else 0)≤∑ A∈F.filter (fun A => outside A=R),weight A := by
    let G := F.filter (fun A => outside A=R)
    let H := G.image (anchorTag p)
    obtain ⟨B,bF,bR⟩ := mem_image.mp rI
    have W (a : Finset V) (h : a∈G) : a∈F ∧ outside a=R := mem_filter.mp h
    have un : (univ : Finset (Fin n))∈H := by
      refine mem_image.mpr ⟨B∪K,mem_filter.mpr ⟨hu B bF K anchor,?_⟩,?_⟩
      · rw [outUnion,bR,outK,union_empty]
      · ext i
        simp only [anchorTag,mem_filter,mem_univ,true_and,mem_union,iff_true]
        exact Or.inr (blockSub i (representative i))
    have cl : ∀ A∈H,∀ B∈H,A∪B∈H := by
      intro a ha b hb
      obtain ⟨A,aG,rfl⟩ := mem_image.mp ha
      obtain ⟨B,bG,rfl⟩ := mem_image.mp hb
      refine mem_image.mpr ⟨A∪B,mem_filter.mpr ⟨hu A (W A aG).1 B (W B bG).1,?_⟩,
        anchorTag_union p A B⟩
      rw [outUnion,(W A aG).2,(W B bG).2,union_self]
    have disj : Disjoint R K := by
      rw [←bR]
      exact Finset.disjoint_left.mpr (fun _ x xK => (mem_sdiff.mp x).2 xK)
    have encode (A : Finset V) (aF : A∈F) (out_eq : outside A=R) :
        anchorTag p A∈H := mem_image.mpr ⟨A,mem_filter.mpr ⟨aF,out_eq⟩,rfl⟩
    have decode (Q : Finset (Fin n)) : Q∈H ↔ R∪Q.biUnion blocks∈F := by
      constructor
      · intro qH
        obtain ⟨A,aG,e⟩ := mem_image.mp qH
        have ar := decomp A (W A aG).1
        rw [(W A aG).2,e] at ar
        exact ar ▸ (W A aG).1
      · intro qF
        let A := R∪Q.biUnion blocks
        have o : outside A=R := by
          ext x
          simp only [outside,A,mem_sdiff,mem_union,mem_biUnion]
          constructor
          · rintro ⟨xR|⟨i,_,xi⟩,xK⟩
            · exact xR
            · exact (xK (blockSub i xi)).elim
          · intro xR
            exact ⟨Or.inl xR,fun xK => Finset.disjoint_left.mp disj xR xK⟩
        have t : anchorTag p A=Q := by
          ext i
          simp only [anchorTag,mem_filter,mem_univ,true_and,A,mem_union,mem_biUnion]
          constructor
          · rintro (pR|⟨j,jQ,pj⟩)
            · exact (Finset.disjoint_left.mp disj pR (blockSub i (representative i))).elim
            · by_cases e : i=j
              · rwa [e]
              · exact (Finset.disjoint_left.mp (pair i j e) (representative i) pj).elim
          · intro iQ
            exact Or.inr ⟨i,iQ,representative i⟩
        exact t ▸ encode A qF o
    have empty : (∅ : Finset (Fin n))∈H ↔ R∈F := by
      constructor
      · intro h
        obtain ⟨A,aG,e⟩ := mem_image.mp h
        have ar : A=R := by
          rw [decomp A (W A aG).1,(W A aG).2,e]
          simp
        exact ar ▸ (W A aG).1
      · intro rF
        refine mem_image.mpr ⟨R,mem_filter.mpr ⟨rF,?_⟩,?_⟩
        · ext x
          exact ⟨fun a => (mem_sdiff.mp a).1,fun a => mem_sdiff.mpr
            ⟨a,fun k => Finset.disjoint_left.mp disj a k⟩⟩
        · ext i
          simp only [anchorTag,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
          exact fun rp => Finset.disjoint_left.mp disj rp (blockSub i (representative i))
    have inj : Set.InjOn (anchorTag p) G := by
      intro A aG B bG eq
      rw [decomp A (W A aG).1,decomp B (W B bG).1,(W A aG).2,(W B bG).2,eq]
    change bonus R - (if R∈F then cost R else 0)≤∑ A∈G,weight A
    have sum_eq : (∑ A∈G,weight A)=∑ a∈H,blockFiberWeight (fun i => (blocks i).card) R.card a := by
      rw [show H=G.image (anchorTag p) by rfl,sum_image inj]
      apply sum_congr rfl
      intro A aG
      rw [weight_eq A (W A aG).1,(W A aG).2]
    rw [sum_eq]
    simp only [←empty]
    exact fiberBound R H disj un cl encode decode
  have lower := sum_le_sum (s:=F.image outside) (fun R rR => slice R rR)
  rw [sum_fiberwise_of_maps_to (t:=F.image outside) (fun A aF => mem_image_of_mem _ aF) weight,
    sum_sub_distrib,←sum_filter] at lower
  have domain : (F.image outside).filter (fun R => R∈F)=F.filter (fun A => Disjoint A K) := by
    ext R
    simp only [mem_filter]
    constructor
    · rintro ⟨r,rF⟩
      obtain ⟨A,_,rfl⟩ := mem_image.mp r
      exact ⟨rF,Finset.disjoint_left.mpr (fun _ w h => (mem_sdiff.mp w).2 h)⟩
    · rintro ⟨rF,disj⟩
      refine ⟨mem_image.mpr ⟨R,rF,?_⟩,rF⟩
      ext x
      exact ⟨fun a => (mem_sdiff.mp a).1,fun a => mem_sdiff.mpr
        ⟨a,fun k => Finset.disjoint_left.mp disj a k⟩⟩
  rw [domain] at lower
  have tot : (∑ i : Fin n,score F (p i))=(∑ A∈F,weight A) := by
    unfold score weight
    exact sum_comm
  rw [tot]
  change (∑ R∈F.image outside,bonus R)≤
    (∑ A∈F,weight A)+∑ A∈F.filter (fun A => Disjoint A K),cost A
  omega

/-- Transport a lower bound from each fiber, charging only members
disjoint from the anchor. The parameter `cost` may use the complete
outside footprint, not just its cardinality. -/
theorem sum_score_blocks_add_disjoint_credit_with_traces
    {n : ℕ} (F : Finset (Finset V))
    (blocks : Fin n → Finset V) (p : Fin n → V)
    (representative : ∀ i, p i∈blocks i)
    (pair : ∀ i j, i≠j → Disjoint (blocks i) (blocks j))
    (tied : ∀ A∈F, ∀ i, ∀ x∈blocks i, x∈A ↔ p i∈A)
    (anchor : (univ.biUnion blocks)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (cost : Finset V → ℤ)
    (fiberBound : ∀ R : Finset V, ∀ H : Finset (Finset (Fin n)),
      Disjoint R (univ.biUnion blocks) →
      (univ : Finset (Fin n))∈H →
      (∀ A∈H,∀ B∈H,A∪B∈H) →
      (∀ A∈F,A \ (univ.biUnion blocks)=R →
        (univ.filter (fun i => p i∈A))∈H) →
      (∀ Q : Finset (Fin n), Q∈H ↔ R∪Q.biUnion blocks∈F) →
      -(if (∅ : Finset (Fin n))∈H then cost R else 0) ≤
      ∑ Q∈H, blockFiberWeight (fun i => (blocks i).card) R.card Q) :
    0≤(∑ i : Fin n,score F (p i))+
      ∑ A∈F.filter (fun A => Disjoint A (univ.biUnion blocks)),cost A := by
  have h := sum_score_blocks_credit_bonus F blocks p representative pair tied
    anchor hu cost (fun _ => 0)
    (fun R H disj top cl enc dec => by simpa only [zero_sub] using fiberBound R H disj top cl enc dec)
  simpa using h

/-- Transport a lower bound from each fiber, charging only members
disjoint from the anchor. The parameter `cost` may use the complete
outside footprint, not just its cardinality. -/
theorem sum_score_blocks_add_disjoint_credit
    {n : ℕ} (F : Finset (Finset V))
    (blocks : Fin n → Finset V) (p : Fin n → V)
    (representative : ∀ i, p i∈blocks i)
    (pair : ∀ i j, i≠j → Disjoint (blocks i) (blocks j))
    (tied : ∀ A∈F, ∀ i, ∀ x∈blocks i, x∈A ↔ p i∈A)
    (anchor : (univ.biUnion blocks)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (cost : Finset V → ℤ)
    (fiberBound : ∀ R : Finset V, ∀ H : Finset (Finset (Fin n)),
      (univ : Finset (Fin n))∈H →
      (∀ A∈H,∀ B∈H,A∪B∈H) →
      -(if (∅ : Finset (Fin n))∈H then cost R else 0) ≤
      ∑ Q∈H, blockFiberWeight (fun i => (blocks i).card) R.card Q) :
    0≤(∑ i : Fin n,score F (p i))+
      ∑ A∈F.filter (fun A => Disjoint A (univ.biUnion blocks)),cost A := by
  exact sum_score_blocks_add_disjoint_credit_with_traces F blocks p representative pair tied
    anchor hu cost (fun R H _ top cl _ _ => fiberBound R H top cl)

#print axioms sum_score_blocks_credit_bonus
#print axioms sum_score_blocks_add_disjoint_credit_with_traces
#print axioms sum_score_blocks_add_disjoint_credit
end UnionClosedBoundary
