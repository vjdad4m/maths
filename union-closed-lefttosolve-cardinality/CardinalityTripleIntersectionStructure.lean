import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Lemmas

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem one_in_inter (X : Finset V) {a b c : V}
    (aX : a∈X) (bX : b∉X) (cX : c∉X) :
    (X∩({a,b,c}:Finset V)).card=1 := by
  rw [inter_insert_of_mem aX,inter_insert_of_notMem bX,inter_singleton_of_notMem cX]
  simp

private theorem three_subset (X : Finset V) {a b c : V}
    (aX : a∈X) (bX : b∈X) (cX : c∈X) : ({a,b,c}:Finset V)⊆X := by
  intro w h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> assumption

/-- Two triples sharing a pair already impose a rigid local structure
on any triple that meets neither in exactly one element. -/
theorem no_single_intersection_pair_dichotomy
    (X : Finset V) (a b c d : V) (x3 : X.card=3)
    (_ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (cd : c≠d)
    (first : (X∩({a,b,c}:Finset V)).card≠1)
    (second : (X∩({a,b,d}:Finset V)).card≠1) :
    Disjoint X ({a,b,c,d}:Finset V) ∨
      ({a,b}:Finset V)⊆X ∨ X=({a,c,d}:Finset V) ∨ X={b,c,d} := by
  by_cases aX : a∈X
  · by_cases bX : b∈X
    · exact Or.inr (Or.inl (by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨aX,bX⟩))
    have cX : c∈X := by
      by_contra nc
      exact first (one_in_inter X aX bX nc)
    have dX : d∈X := by
      by_contra nd
      exact second (one_in_inter X aX bX nd)
    exact Or.inr (Or.inr (Or.inl ((eq_of_subset_of_card_le
      (three_subset X aX cX dX) (by simp [x3,ac,ad,cd])).symm)))
  by_cases bX : b∈X
  · have cX : c∈X := by
      by_contra nc
      apply first
      rw [show ({a,b,c}:Finset V)={b,a,c} by ext w; simp only [mem_insert,mem_singleton]; tauto]
      exact one_in_inter X bX aX nc
    have dX : d∈X := by
      by_contra nd
      apply second
      rw [show ({a,b,d}:Finset V)={b,a,d} by ext w; simp only [mem_insert,mem_singleton]; tauto]
      exact one_in_inter X bX aX nd
    exact Or.inr (Or.inr (Or.inr ((eq_of_subset_of_card_le
      (three_subset X bX cX dX) (by simp [x3,bc,bd,cd])).symm)))
  have cX : c∉X := by
    intro cX
    apply first
    rw [show ({a,b,c}:Finset V)={c,a,b} by ext w; simp only [mem_insert,mem_singleton]; tauto]
    exact one_in_inter X cX aX bX
  have dX : d∉X := by
    intro dX
    apply second
    rw [show ({a,b,d}:Finset V)={d,a,b} by ext w; simp only [mem_insert,mem_singleton]; tauto]
    exact one_in_inter X dX aX bX
  refine Or.inl (Finset.disjoint_left.mpr ?_)
  intro w hw h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> contradiction

#print axioms no_single_intersection_pair_dichotomy

/-- Around two triples sharing a pair, a family avoiding singleton
intersections separates into a book (all incident triples contain the
same pair) or a component supported on four points. No ambient bound
or union-closure hypothesis is needed. -/
theorem no_single_intersection_component
    (H : Finset (Finset V)) (allThree : ∀ X∈H,X.card=3)
    (avoid : ∀ X∈H,∀ Y∈H,(X∩Y).card≠1)
    (a b c d : V) (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (first : ({a,b,c}:Finset V)∈H) (second : ({a,b,d}:Finset V)∈H) :
    ∃ C : Finset V, ({a,b,c}:Finset V)⊆C ∧ ({a,b,d}:Finset V)⊆C ∧
      (∀ X∈H,Disjoint X C ∨ X⊆C) ∧
      (C.card=4 ∨ ∀ X∈H,X⊆C → ({a,b}:Finset V)⊆X) := by
  classical
  let D : Finset V := {a,b,c,d}
  let K : Finset V := {a,b}
  have aD : a∈D := by simp [D]
  have bD : b∈D := by simp [D]
  have left : ({a,b,c}:Finset V)⊆D := by simp [D]
  have right : ({a,b,d}:Finset V)⊆D := by simp [D]
  have altL : ({a,c,d}:Finset V)⊆D := by simp [D]
  have altR : ({b,c,d}:Finset V)⊆D := by simp [D]
  have d4 : D.card=4 := by simp [D,ab,ac,ad,bc,bd,cd]
  have kL : K⊆({a,b,c}:Finset V) := by simp [K]
  have kR : K⊆({a,b,d}:Finset V) := by simp [K]
  have alternatives (X : Finset V) (h : X∈H) :
      Disjoint X D ∨ K⊆X ∨ X=({a,c,d}:Finset V) ∨ X={b,c,d} :=
    no_single_intersection_pair_dichotomy X a b c d (allThree X h)
      ab ac ad bc bd cd (avoid X h _ first) (avoid X h _ second)
  by_cases extra : ∃ p∈K,({p,c,d}:Finset V)∈H
  · obtain ⟨p,pK,hp⟩ := extra
    refine ⟨D,left,right,?_,Or.inl d4⟩
    intro X x
    rcases alternatives X x with dis|sub|rfl|rfl
    · exact Or.inl dis
    · refine Or.inr ?_
      by_contra! no
      have aX : a∈X := sub (by simp [K])
      have bX : b∈X := sub (by simp [K])
      have cX : c∉X := by
        intro h
        have Xeq : ({a,b,c}:Finset V)=X :=
          eq_of_subset_of_card_le (three_subset X aX bX h) (by simp [allThree X x,ab,ac,bc])
        exact no (Xeq ▸ left)
      have dX : d∉X := by
        intro h
        have Xeq : ({a,b,d}:Finset V)=X :=
          eq_of_subset_of_card_le (three_subset X aX bX h) (by simp [allThree X x,ab,ad,bd])
        exact no (Xeq ▸ right)
      exact avoid X x _ hp (one_in_inter X (sub pK) cX dX)
    · exact Or.inr altL
    · exact Or.inr altR
  let B := H.filter (fun X => K⊆X)
  let C : Finset V := B.biUnion id
  have page_le (X : Finset V) (h : X∈H) (core : K⊆X) : X⊆C := by
    intro p hp
    exact mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨h,core⟩,hp⟩
  have absentA : ({a,c,d}:Finset V)∉H := fun h => extra ⟨a,by simp [K],h⟩
  have absentB : ({b,c,d}:Finset V)∉H := fun h => extra ⟨b,by simp [K],h⟩
  have bookOrDisjoint (X : Finset V) (h : X∈H) :
      Disjoint X C ∨ K⊆X := by
    rcases alternatives X h with dis|sub|rfl|rfl
    · refine Or.inl (Finset.disjoint_left.mpr ?_)
      intro p pX pC
      obtain ⟨Y,yB,pY⟩ := mem_biUnion.mp pC
      obtain ⟨yH,ky⟩ := mem_filter.mp yB
      have aY : a∈Y := ky (by simp [K])
      have bY : b∈Y := ky (by simp [K])
      have na : a∉X := fun ax => Finset.disjoint_left.mp dis ax aD
      have nb : b∉X := fun bx => Finset.disjoint_left.mp dis bx bD
      have pa : p≠a := fun e => na (e ▸ pX)
      have pb : p≠b := fun e => nb (e ▸ pX)
      have eq : ({p,a,b}:Finset V)=Y :=
        eq_of_subset_of_card_le (three_subset Y pY aY bY) (by simp [allThree Y yH,pa,pb,ab])
      exact avoid X h Y yH (eq ▸ one_in_inter X pX na nb)
    · exact Or.inr sub
    · exact False.elim (absentA h)
    · exact False.elim (absentB h)
  refine ⟨C,page_le _ first kL,page_le _ second kR,?_,Or.inr ?_⟩
  · intro X x
    exact (bookOrDisjoint X x).imp_right (page_le X x)
  · intro X x sub
    rcases bookOrDisjoint X x with dis|k
    · obtain ⟨w,wx⟩ := card_pos.mp (show 0<X.card by rw [allThree X x]; decide)
      exact False.elim (Finset.disjoint_left.mp dis wx (sub wx))
    · exact k

#print axioms no_single_intersection_component

/-- Realize any pair of triples having a two-element intersection as
two three-point pages with the same two-point core. -/
theorem no_single_intersection_pair_coordinates
    (A B : Finset V) (a3 : A.card=3) (b3 : B.card=3) (two : (A∩B).card=2) :
    ∃ a b c d : V, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
      A={a,b,c} ∧ B={a,b,d} := by
  classical
  obtain ⟨a,b,ab,inter⟩ := card_eq_two.mp two
  have leftCard : (A\B).card=1 := by rw [card_sdiff,inter_comm B A,two,a3]
  have rightCard : (B\A).card=1 := by rw [card_sdiff,two,b3]
  obtain ⟨c,left⟩ := card_eq_one.mp leftCard
  obtain ⟨d,right⟩ := card_eq_one.mp rightCard
  have aa : a∈A∩B := by rw [inter]; simp
  have bb : b∈A∩B := by rw [inter]; simp
  have cc : c∈A\B := by rw [left]; simp
  have dd : d∈B\A := by rw [right]; simp
  obtain ⟨aA,aB⟩ := mem_inter.mp aa
  obtain ⟨bA,bB⟩ := mem_inter.mp bb
  obtain ⟨cA,cB⟩ := mem_sdiff.mp cc
  obtain ⟨dB,dA⟩ := mem_sdiff.mp dd
  refine ⟨a,b,c,d,ab,fun h => cB (h ▸ aB),fun h => dA (h ▸ aA),
    fun h => cB (h ▸ bB),fun h => dA (h ▸ bA),fun h => dA (h ▸ cA),?_,?_⟩
  · calc
      A = (A\B)∪(A∩B) := (sdiff_union_inter A B).symm
      _ = {a,b,c} := by rw [left,inter]; ext w; simp only [mem_union,mem_insert,mem_singleton]; tauto
  · calc
      B = (B\A)∪(B∩A) := (sdiff_union_inter B A).symm
      _ = {a,b,d} := by rw [right,inter_comm B A,inter]; ext w; simp only [mem_union,mem_insert,mem_singleton]; tauto

/-- Each triple lies in a separating block: an isolated triple, a
four-point block, or a book with a common two-point core. All other
triples are disjoint from that block. -/
theorem no_single_intersection_separating_block
    (H : Finset (Finset V)) (allThree : ∀ X∈H,X.card=3)
    (avoid : ∀ X∈H,∀ Y∈H,(X∩Y).card≠1)
    (A : Finset V) (aH : A∈H) :
    ∃ C : Finset V, A⊆C ∧ (∀ X∈H,Disjoint X C ∨ X⊆C) ∧
      (C.card=3 ∨ C.card=4 ∨
        ∃ K : Finset V, K.card=2 ∧ ∀ X∈H,X⊆C → K⊆X) := by
  classical
  by_cases isolated : ∀ B∈H,B≠A → Disjoint B A
  · refine ⟨A,subset_refl _,?_,Or.inl (allThree _ aH)⟩
    intro X x
    by_cases e : X=A
    · exact Or.inr (e ▸ subset_refl _)
    · exact Or.inl (isolated X x e)
  push Not at isolated
  obtain ⟨B,bH,other,notD⟩ := isolated
  have lower : 0<(A∩B).card := by
    apply card_pos.mpr
    by_contra! zero
    have e : A∩B=∅ := zero
    exact notD (Finset.disjoint_iff_inter_eq_empty.mpr e).symm
  have upper : (A∩B).card<3 := by
    by_contra! large
    have eqA : A∩B=A := eq_of_subset_of_card_le inter_subset_left (by rw [allThree _ aH]; exact large)
    have eqB : A∩B=B := eq_of_subset_of_card_le inter_subset_right (by rw [allThree _ bH]; exact large)
    exact other (eqB.symm.trans eqA)
  have noOne : (A∩B).card≠1 := avoid A aH B bH
  have two : (A∩B).card=2 := by omega
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eA,eB⟩ :=
    no_single_intersection_pair_coordinates A B (allThree _ aH) (allThree _ bH) two
  obtain ⟨C,subC,_,sep,desc⟩ := no_single_intersection_component H allThree avoid a b c d
    ab ac ad bc bd cd (eA ▸ aH) (eB ▸ bH)
  refine ⟨C,eA.symm ▸ subC,sep,Or.inr ?_⟩
  rcases desc with four|book
  · exact Or.inl four
  · exact Or.inr ⟨{a,b},by simp [ab],book⟩

#print axioms no_single_intersection_pair_coordinates
#print axioms no_single_intersection_separating_block

/-- The same arbitrary-order classification applied to the triple
members of a set family which can also contain other ranks. -/
theorem triple_layer_separating_block
    (F : Finset (Finset V))
    (noOne : ∀ X∈F, X.card=3 → ∀ Y∈F, Y.card=3 → (X∩Y).card≠1)
    (A : Finset V) (aF : A∈F) (a3 : A.card=3) :
    ∃ C : Finset V, A⊆C ∧ (∀ X∈F,X.card=3 → Disjoint X C ∨ X⊆C) ∧
      (C.card=3 ∨ C.card=4 ∨
        ∃ K : Finset V, K.card=2 ∧ ∀ X∈F,X.card=3 → X⊆C → K⊆X) := by
  let H := F.filter (fun X => X.card=3)
  have memH : ∀ X : Finset V, X∈H ↔ X∈F ∧ X.card=3 := fun _ => mem_filter
  have cards (X : Finset V) (xH : X∈H) : X.card=3 := ((memH X).1 xH).2
  obtain ⟨C,sub,sep,kind⟩ := no_single_intersection_separating_block H cards
    (fun X x Y y => noOne X ((memH X).1 x).1 (cards X x) Y ((memH Y).1 y).1 (cards Y y)) A
    ((memH A).2 ⟨aF,a3⟩)
  refine ⟨C,sub,fun X x h => sep X ((memH X).2 ⟨x,h⟩),?_⟩
  rcases kind with z|z|⟨K,k2,k⟩
  · exact Or.inl z
  · exact Or.inr (Or.inl z)
  · exact Or.inr (Or.inr ⟨K,k2,fun X x h => k X ((memH X).2 ⟨x,h⟩)⟩)

#print axioms triple_layer_separating_block
end UnionClosedBoundary
