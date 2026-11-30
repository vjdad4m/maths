import CardinalityTripleIntersectionStructure
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem triple_count_small_block
    (G : Finset (Finset V)) (U : Finset V)
    (allThree : ∀ A∈G,A.card=3)
    (inside : ∀ A∈G,A⊆U) (small : U.card≤4) :
    G.card≤U.card := by
  have sub : G⊆U.powersetCard 3 := fun A a =>
    mem_powersetCard.mpr ⟨inside A a,allThree A a⟩
  have h := card_le_card sub
  rw [card_powersetCard] at h
  have casesU : U.card=0 ∨ U.card=1 ∨ U.card=2 ∨ U.card=3 ∨ U.card=4 := by omega
  rcases casesU with q|q|q|q|q <;> rw [q] at h ⊢ <;> exact h.trans (by decide +kernel)

/-- The pages of a book inject into its points outside the common core. -/
theorem triple_book_size_le
    (G : Finset (Finset V)) (U K : Finset V)
    (k2 : K.card=2)
    (allThree : ∀ A∈G,A.card=3)
    (inside : ∀ A∈G,A⊆U)
    (common : ∀ A∈G,K⊆A) :
    G.card≤(U\K).card := by
  let I := G.image (fun A => A\K)
  have inj : I.card=G.card := by
    apply card_image_of_injOn
    intro A a B b hb
    have ka := common A a
    have kb := common B b
    ext v
    by_cases k : v∈K
    · exact iff_of_true (ka k) (kb k)
    · change A\K=B\K at hb
      have eq : v∈A\K ↔ v∈B\K := by rw [hb]
      simpa [mem_sdiff,k] using eq
  have incl : I⊆(U\K).powersetCard 1 := by
    intro A a
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    apply mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨xb,nk⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨inside B b xb,nk⟩
    · rw [card_sdiff_of_subset (common B b),allThree B b,k2]
  have le := card_le_card incl
  rwa [inj,card_powersetCard,Nat.choose_one_right] at le

/-- A 3-uniform family in which no two triples meet in exactly one point
has no more triples than points in their union. This is a global
arbitrary-size bound, attained by disjoint complete four-point blocks. -/
theorem no_single_intersection_card_le_support
    (H : Finset (Finset V)) (allThree : ∀ A∈H,A.card=3)
    (avoid : ∀ A∈H,∀ B∈H,(A∩B).card≠1) :
    H.card≤(H.biUnion id).card := by
  classical
  induction H using Finset.strongInduction with
  | H H ih =>
    by_cases emp : H=∅
    · simp [emp]
    obtain ⟨A,aH⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨C,ac,sep,kind⟩ := no_single_intersection_separating_block H allThree avoid A aH
    let G := H.filter (fun X => X⊆C)
    let F := H.filter (fun X => ¬X⊆C)
    let UG := G.biUnion id
    let UF := F.biUnion id
    have gH : G⊆H := filter_subset _ _
    have fH : F⊆H := filter_subset _ _
    have aG : A∈G := mem_filter.mpr ⟨aH,ac⟩
    have aNotF : A∉F := fun h => (mem_filter.mp h).2 ac
    have fsmall : F⊂H := Finset.ssubset_iff_subset_ne.mpr
      ⟨fH,fun e => aNotF (e.symm ▸ aH)⟩
    have rest := ih F fsmall (fun B b => allThree B (fH b))
      (fun B b D d => avoid B (fH b) D (fH d))
    have rest' : F.card≤UF.card := rest
    have uGC : UG⊆C := by
      intro x hx
      obtain ⟨X,xG,hxX⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp xG).2 hxX
    have inside (X : Finset V) (xG : X∈G) : X⊆UG :=
      fun w wX => mem_biUnion.mpr ⟨X,xG,wX⟩
    have gscore : G.card≤UG.card := by
      rcases kind with small|small|⟨K,k2,kcommon⟩
      · exact triple_count_small_block G UG (fun B b => allThree B (gH b)) inside
          ((card_le_card uGC).trans (by omega))
      · exact triple_count_small_block G UG (fun B b => allThree B (gH b)) inside
          ((card_le_card uGC).trans (by omega))
      · exact (triple_book_size_le G UG K k2 (fun B b => allThree B (gH b)) inside
          (fun B b => kcommon B (gH b) (mem_filter.mp b).2)).trans (card_le_card sdiff_subset)
    have gap : Disjoint UG UF := by
      apply Finset.disjoint_left.mpr
      intro w wg wf
      obtain ⟨B,bF,wB⟩ := mem_biUnion.mp wf
      have dis := (sep B (fH bF)).resolve_right (mem_filter.mp bF).2
      exact Finset.disjoint_left.mp dis wB (uGC wg)
    have inU : UG∪UF⊆H.biUnion id := by
      intro w hw
      rcases mem_union.mp hw with wg|wf
      · obtain ⟨B,bG,wb⟩ := mem_biUnion.mp wg
        exact mem_biUnion.mpr ⟨B,gH bG,wb⟩
      · obtain ⟨B,bF,wb⟩ := mem_biUnion.mp wf
        exact mem_biUnion.mpr ⟨B,fH bF,wb⟩
    have split : G.card+F.card=H.card := card_filter_add_card_filter_not _
    have bound := card_le_card inU
    rw [card_union_of_disjoint gap] at bound
    omega

#print axioms triple_book_size_le
#print axioms no_single_intersection_card_le_support

/-- In the sharp case, the component of each triple is the full family
of four triples on a four-element set. No other member meets that set. -/
theorem no_single_intersection_equality_four_block
    (H : Finset (Finset V)) (allThree : ∀ A∈H,A.card=3)
    (avoid : ∀ A∈H,∀ B∈H,(A∩B).card≠1)
    (tight : H.card=(H.biUnion id).card)
    (A : Finset V) (aH : A∈H) :
    ∃ U : Finset V, A⊆U ∧ U.card=4 ∧
      U.powersetCard 3⊆H ∧ (∀ X∈H,Disjoint X U ∨ X⊆U) := by
  classical
  obtain ⟨C,ac,sep,kind⟩ := no_single_intersection_separating_block H allThree avoid A aH
  let G := H.filter (fun X => X⊆C)
  let F := H.filter (fun X => ¬X⊆C)
  let U := G.biUnion id
  let W := F.biUnion id
  have gH : G⊆H := filter_subset _ _
  have fH : F⊆H := filter_subset _ _
  have aG : A∈G := mem_filter.mpr ⟨aH,ac⟩
  have gc : ∀ X∈G,X.card=3 := fun X h => allThree X (gH h)
  have rest : F.card≤W.card := no_single_intersection_card_le_support F
    (fun X x => allThree X (fH x))
    (fun X x Y y => avoid X (fH x) Y (fH y))
  have uC : U⊆C := by
    intro v hv
    obtain ⟨X,xG,vX⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp xG).2 vX
  have atU (X : Finset V) (xG : X∈G) : X⊆U :=
    fun w wX => mem_biUnion.mpr ⟨X,xG,wX⟩
  have gap : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro w wu ww
    obtain ⟨B,bF,wB⟩ := mem_biUnion.mp ww
    have dis := (sep B (fH bF)).resolve_right (mem_filter.mp bF).2
    exact Finset.disjoint_left.mp dis wB (uC wu)
  have inU : U∪W⊆H.biUnion id := by
    intro w hw
    rcases mem_union.mp hw with wu|ww
    · obtain ⟨B,bG,wb⟩ := mem_biUnion.mp wu
      exact mem_biUnion.mpr ⟨B,gH bG,wb⟩
    · obtain ⟨B,bF,wb⟩ := mem_biUnion.mp ww
      exact mem_biUnion.mpr ⟨B,fH bF,wb⟩
  have split : G.card+F.card=H.card := card_filter_add_card_filter_not _
  have bound := card_le_card inU
  rw [card_union_of_disjoint gap,←tight,←split] at bound
  have gLower : U.card≤G.card := by omega
  have threeLe : 3≤U.card := by
    have h := card_le_card (atU A aG)
    rwa [allThree _ aH] at h
  have uSmall : U.card≤4 := by
    rcases kind with s|s|⟨K,k2,book⟩
    · exact (card_le_card uC).trans (by omega)
    · exact (card_le_card uC).trans (by omega)
    have kU := (book A aH ac).trans (atU A aG)
    have h := triple_book_size_le G U K k2 gc atU
      (fun B b => book B (gH b) (mem_filter.mp b).2)
    rw [card_sdiff_of_subset kU,k2] at h
    omega
  have gP : G⊆U.powersetCard 3 := fun X x => mem_powersetCard.mpr ⟨atU X x,gc X x⟩
  have cnt := card_le_card gP
  rw [card_powersetCard] at cnt
  have u4 : U.card=4 := by
    by_contra! bad
    have u3 : U.card=3 := by omega
    rw [u3] at cnt
    have v : Nat.choose 3 3=1 := by decide +kernel
    omega
  have all : U.powersetCard 3=G := by
    symm
    refine eq_of_subset_of_card_le gP ?_
    rw [card_powersetCard,u4]
    have v : Nat.choose 4 3=4 := by decide +kernel
    omega
  refine ⟨U,atU A aG,u4,all.symm ▸ gH,?_⟩
  intro X x
  rcases sep X x with dis|ins
  · exact Or.inl (dis.mono_right uC)
  · exact Or.inr (atU X (mem_filter.mpr ⟨x,ins⟩))

#print axioms no_single_intersection_equality_four_block
end UnionClosedBoundary
