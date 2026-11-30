import CardinalityTripleIntersectionStructure

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- All triples in an arbitrary-size family without one-point
intersections live in disjoint blocks: isolated triples, four-point
blocks, or books with a two-point core. The blocks cover exactly the
points used by the triples. -/
theorem no_single_intersection_support_partition
    (H : Finset (Finset V)) (allThree : ∀ X∈H,X.card=3)
    (avoid : ∀ X∈H,∀ Y∈H,(X∩Y).card≠1) :
    ∃ P : Finset (Finset V),
      (∀ B∈P,∀ D∈P,B≠D → Disjoint B D) ∧
      P.biUnion id=H.biUnion id ∧
      (∀ X∈H,∃ B∈P,X⊆B) ∧
      ∀ B∈P, B.card=3 ∨ B.card=4 ∨
        ∃ K : Finset V, K.card=2 ∧ ∀ X∈H,X⊆B → K⊆X := by
  classical
  induction H using Finset.strongInduction with
  | H H ih =>
    by_cases emp : H=∅
    · subst H
      exact ⟨∅,by simp⟩
    obtain ⟨A,aH⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨C,ac,sep,kind⟩ := no_single_intersection_separating_block H allThree avoid A aH
    let G := H.filter (fun X => X⊆C)
    let F := H.filter (fun X => ¬X⊆C)
    let UG := G.biUnion id
    let UF := F.biUnion id
    have fH : F⊆H := filter_subset _ _
    have aG : A∈G := mem_filter.mpr ⟨aH,ac⟩
    have aNotF : A∉F := fun h => (mem_filter.mp h).2 ac
    have smaller : F⊂H := Finset.ssubset_iff_subset_ne.mpr ⟨fH,fun e => aNotF (e.symm ▸ aH)⟩
    obtain ⟨Q,dp,coverQ,subsetQ,kindQ⟩ := ih F smaller
      (fun B b => allThree B (fH b)) (fun B b D d => avoid B (fH b) D (fH d))
    have inside (X : Finset V) (xG : X∈G) : X⊆UG := fun w wx => mem_biUnion.mpr ⟨X,xG,wx⟩
    have ugC : UG⊆C := by
      intro w wg
      obtain ⟨X,xG,wX⟩ := mem_biUnion.mp wg
      exact (mem_filter.mp xG).2 wX
    have gap : Disjoint UG UF := by
      apply Finset.disjoint_left.mpr
      intro w wg wf
      obtain ⟨X,xF,wX⟩ := mem_biUnion.mp wf
      have d := (sep X (fH xF)).resolve_right (mem_filter.mp xF).2
      exact Finset.disjoint_left.mp d wX (ugC wg)
    have dQ (B : Finset V) (bQ : B∈Q) : Disjoint UG B := by
      refine gap.mono_right ?_
      intro w wB
      change w∈F.biUnion id
      rw [←coverQ]
      exact mem_biUnion.mpr ⟨B,bQ,wB⟩
    have total : UG∪UF=H.biUnion id := by
      ext w
      constructor
      · intro hw
        rcases mem_union.mp hw with wg|wf
        · obtain ⟨B,bG,wB⟩ := mem_biUnion.mp wg
          exact mem_biUnion.mpr ⟨B,(mem_filter.mp bG).1,wB⟩
        · obtain ⟨B,bF,wB⟩ := mem_biUnion.mp wf
          exact mem_biUnion.mpr ⟨B,fH bF,wB⟩
      · intro wh
        obtain ⟨B,bH,wB⟩ := mem_biUnion.mp wh
        by_cases bc : B⊆C
        · exact mem_union_left _ (inside B (mem_filter.mpr ⟨bH,bc⟩) wB)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨bH,bc⟩,wB⟩)
    refine ⟨insert UG Q,?_,?_,?_,?_⟩
    · intro B b D d ne
      rcases mem_insert.mp b with rfl|bq
      · rcases mem_insert.mp d with rfl|dq
        · exact False.elim (ne rfl)
        · exact dQ D dq
      · rcases mem_insert.mp d with rfl|dq
        · exact (dQ B bq).symm
        · exact dp B bq D dq ne
    · rw [biUnion_insert]
      change UG∪Q.biUnion id=H.biUnion id
      rw [coverQ]
      exact total
    · intro X x
      by_cases xc : X⊆C
      · exact ⟨UG,mem_insert_self ..,inside X (mem_filter.mpr ⟨x,xc⟩)⟩
      · obtain ⟨B,bq,xb⟩ := subsetQ X (mem_filter.mpr ⟨x,xc⟩)
        exact ⟨B,mem_insert_of_mem bq,xb⟩
    · intro B b
      rcases mem_insert.mp b with rfl|bq
      · have low : 3≤UG.card := by
          have h := card_le_card (inside A aG)
          rwa [allThree _ aH] at h
        have high := card_le_card ugC
        rcases kind with s|s|⟨K,k2,book⟩
        · exact Or.inl (by omega)
        · have h : UG.card=3 ∨ UG.card=4 := by omega
          exact h.imp_right Or.inl
        · exact Or.inr (Or.inr ⟨K,k2,fun X x i => book X x (i.trans ugC)⟩)
      rcases kindQ B bq with s|s|⟨K,k2,book⟩
      · exact Or.inl s
      · exact Or.inr (Or.inl s)
      · refine Or.inr (Or.inr ⟨K,k2,?_⟩)
        intro X x xb
        apply book X _ xb
        refine mem_filter.mpr ⟨x,?_⟩
        intro xc
        obtain ⟨w,wx⟩ := card_pos.mp (show 0<X.card by rw [allThree X x]; decide)
        exact Finset.disjoint_left.mp (dQ B bq) (inside X (mem_filter.mpr ⟨x,xc⟩) wx) (xb wx)

#print axioms no_single_intersection_support_partition
end UnionClosedBoundary
