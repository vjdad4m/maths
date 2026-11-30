import CardinalityTiedAnchorCoreCriteria
import CardinalityTiedPathTriangleCriteria

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem cardinalityWeighted_tied_triples_multiplicity_two
    (D₀ : TiedExpansion V) (H : Finset (Finset V)) (subH : H.biUnion id⊆D₀.index) (hN : H.Nonempty)
    (triples : ∀ A∈H,A.card=3)
    (freq : ∀ p : V,(H.filter (fun D => p∈D)).card≤2) :
    ∃ z∈H.biUnion id,0≤score (D₀.family H) z := by
  classical
  by_cases privatePoint : ∃ A∈H,∃ p∈A,∀ B∈H,B≠A→p∉B
  · obtain ⟨A,a,p,pa,priv⟩ := privatePoint
    obtain ⟨x,_,y,_,xy,xp,yp,shape⟩ := triple_erase_vertex A p pa (triples A a)
    obtain ⟨z,za,good⟩ := generated_tied_private_anchor D₀ H subH A a x y p xy xp yp shape priv
    exact ⟨z,mem_biUnion.mpr ⟨A,a,za⟩,good⟩
  have another (A : Finset V) (a : A∈H) (p : V) (pa : p∈A) :
      ∃ B∈H,B≠A∧p∈B := by
    by_contra! no
    exact privatePoint ⟨A,a,p,pa,no⟩
  by_cases double : ∃ A∈H,∃ B∈H,A≠B∧(A∩B).card=2
  · obtain ⟨A,a,B,b,ab,two⟩ := double
    let K := A∩B
    have ax : (A\B).card=1 := by
      have h := card_sdiff_add_card_inter A B
      have t := triples A a
      omega
    have byy : (B\A).card=1 := by
      have h := card_sdiff_add_card_inter B A
      rw [inter_comm B A] at h
      have t := triples B b
      omega
    obtain ⟨x,ex⟩ := card_eq_one.mp ax
    obtain ⟨y,ey⟩ := card_eq_one.mp byy
    obtain ⟨xA,xB⟩ := mem_sdiff.mp (ex.symm ▸ mem_singleton_self x)
    obtain ⟨yB,yA⟩ := mem_sdiff.mp (ey.symm ▸ mem_singleton_self y)
    have xy : x≠y := fun h => yA (h ▸ xA)
    have xK : x∉K := fun h => xB (mem_inter.mp h).2
    have yK : y∉K := fun h => yA (mem_inter.mp h).1
    have ae : insert x K=A := by
      change insert x (A∩B)=A
      rw [insert_eq,←ex,sdiff_union_inter]
    have be : insert y K=B := by
      change insert y (A∩B)=B
      rw [insert_eq,←ey,inter_comm A B,sdiff_union_inter]
    have clean (D : Finset V) (d : D∈H) (da : D≠insert x K) (db : D≠insert y K) :
        Disjoint D K := by
      apply disjoint_left.mpr
      intro p pd pk
      obtain ⟨pa,pb⟩ := mem_inter.mp pk
      exact third_member_avoids_double_point H p A B D a b d ab
        (fun h => da (h.trans ae.symm)) (fun h => db (h.trans be.symm))
        pa pb (freq p) pd
    obtain ⟨z,zxy,good⟩ := generated_tied_double_core D₀ H subH K x y xy xK yK two
      (ae.symm ▸ a) (be.symm ▸ b) clean
    refine ⟨z,?_,good⟩
    rcases mem_union.mp zxy with za|zb
    · exact mem_biUnion.mpr ⟨A,a,ae ▸ za⟩
    · exact mem_biUnion.mpr ⟨B,b,be ▸ zb⟩
  have small (A B : Finset V) (a : A∈H) (b : B∈H) (ab : A≠B) :
      (A∩B).card≤1 := by
    have ca := triples A a
    have cb := triples B b
    have h := card_le_card (inter_subset_left : A∩B⊆A)
    have no2 : (A∩B).card≠2 := fun eq => double ⟨A,a,B,b,ab,eq⟩
    have no3 : (A∩B).card≠3 := by
      intro eq
      have qa : A∩B=A := eq_of_subset_of_card_le inter_subset_left (by omega)
      have qb : A∩B=B := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ab (qa.symm.trans qb)
    omega
  obtain ⟨B,b⟩ := hN
  have bc := triples B b
  obtain ⟨p,pB⟩ : B.Nonempty := card_pos.mp (by omega)
  have remains : (B.erase p).Nonempty := by
    have e := card_erase_add_one pB
    exact card_pos.mp (by omega)
  obtain ⟨q,qErase⟩ := remains
  obtain ⟨qp,qB⟩ := mem_erase.mp qErase
  obtain ⟨A,a,ab,pA⟩ := another B b p pB
  obtain ⟨C,c,cb,qC⟩ := another B b q qB
  have ac : A≠C := by
    intro eq
    have x : ({q,p}:Finset V)⊆A∩B := by
      intro z h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact mem_inter.mpr ⟨eq.symm ▸ qC,qB⟩
      · exact mem_inter.mpr ⟨pA,pB⟩
    have h := card_le_card x
    have e : ({q,p}:Finset V).card=2 := by simp [card_insert_of_notMem,qp]
    rw [e] at h
    have bnd := small A B a b ab
    omega
  have abi : (A∩B).card=1 := by
    have h := card_pos.mpr (show (A∩B).Nonempty from ⟨p,mem_inter.mpr ⟨pA,pB⟩⟩)
    have e := small A B a b ab
    omega
  have bci : (B∩C).card=1 := by
    have h := card_pos.mpr (show (B∩C).Nonempty from ⟨q,mem_inter.mpr ⟨qB,qC⟩⟩)
    have e := small B C b c cb.symm
    omega
  by_cases s : Disjoint A C
  · obtain ⟨z,hs,good⟩ := generated_tied_path_of_degree_two D₀ H subH A B C a b c
      (triples A a) bc (triples C c) abi bci s freq
    refine ⟨z,?_,good⟩
    rcases mem_union.mp hs with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_biUnion.mpr ⟨A,a,h⟩
      · exact mem_biUnion.mpr ⟨B,b,h⟩
    · exact mem_biUnion.mpr ⟨C,c,h⟩
  · have cai : (C∩A).card=1 := by
      have h : (C∩A).Nonempty := by
        by_contra! e
        exact s (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm]; exact e))
      have o := card_pos.mpr h
      have e := small C A c a ac.symm
      omega
    have none : (A∩B)∩C=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z h
      obtain ⟨zz,zc⟩ := mem_inter.mp h
      obtain ⟨za,zb⟩ := mem_inter.mp zz
      exact third_member_avoids_double_point H z A B C a b c ab ac.symm cb za zb (freq z) zc
    obtain ⟨z,hs,good⟩ := generated_tied_triangle_of_degree_two D₀ H subH A B C a b c
      (triples A a) bc (triples C c) abi bci cai none freq
    refine ⟨z,?_,good⟩
    rcases mem_union.mp hs with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_biUnion.mpr ⟨A,a,h⟩
      · exact mem_biUnion.mpr ⟨B,b,h⟩
    · exact mem_biUnion.mpr ⟨C,c,h⟩

/-- The tied triples need not obey any occurrence bound. If a
representative has at least three occurrences, its three
generator members use the tied common-point forcing theorem. -/
theorem cardinalityWeighted_tied_generated_triples
    (D₀ : TiedExpansion V) (H : Finset (Finset V)) (subH : H.biUnion id⊆D₀.index)
    (hn : H.Nonempty) (rank : ∀ A∈H,A.card=3) :
    ∃ z∈H.biUnion id,0≤score (D₀.family H) z := by
  classical
  by_cases freq : ∀ x : V,(H.filter (fun A => x∈A)).card≤2
  · exact cardinalityWeighted_tied_triples_multiplicity_two D₀ H subH hn rank freq
  push Not at freq
  obtain ⟨p,hp⟩ := freq
  let S := H.filter (fun A => p∈A)
  obtain ⟨K,sub,kc⟩ := exists_subset_card_eq (show 3≤S.card from hp)
  let f : Fin 3 ≃ ↥K := Fintype.equivOfCardEq (by simpa using kc.symm)
  let T (i : Fin 3) := (f i).val
  have inH (i : Fin 3) : T i∈H := (mem_filter.mp (sub (f i).property)).1
  have cp (i : Fin 3) : p∈T i := (mem_filter.mp (sub (f i).property)).2
  have dit : Function.Injective T := fun _ _ h => f.injective (Subtype.ext h)
  have on : threeSupport T⊆H.biUnion id := by
    intro x xm
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp xm
    exact mem_biUnion.mpr ⟨T i,inH i,xi⟩
  obtain ⟨z,zT,good⟩ := cardinalityWeighted_three_common_tied_triples
    (D₀.family H) T D₀.block (fun x h => D₀.rep x (subH (on h)))
    (fun i hi j hj ne => D₀.separated (subH (on hi)) (subH (on hj)) ne)
    (fun i => D₀.family_generator H (T i) (inH i)) (fun i => rank _ (inH i))
    dit p cp (D₀.family_closed H) (fun A a x h => D₀.family_tied H subH A a x (subH (on h)))
  exact ⟨z,on zT,good⟩

/-- Complete rank three after collapsing tied blocks: every
generator is a union of at most three blocks; the blocks may
have unequal and arbitrarily large cardinalities. -/
theorem cardinalityWeighted_generated_at_most_three_tied_blocks
    (D₀ : TiedExpansion V) (H : Finset (Finset V)) (subH : H.biUnion id⊆D₀.index)
    (used : (H.biUnion id).Nonempty) (rank : ∀ A∈H,A.card≤3) :
    ∃ z∈H.biUnion id,0≤score (D₀.family H) z := by
  classical
  by_cases low : ∃ A∈H,0<A.card ∧ A.card≤2
  · obtain ⟨A,a,ap,ar⟩ := low
    have on : A⊆H.biUnion id := fun _ h => mem_biUnion.mpr ⟨A,a,h⟩
    have lift : A⊆D₀.index := on.trans subH
    have tied : ∀ W∈D₀.family H,∀ x∈A,(x∈W→D₀.block x⊆W) ∧
        (x∉W→Disjoint W (D₀.block x)) :=
      fun W w x h => D₀.family_tied H subH W w x (lift h)
    have all : ∀ I∈A.powersetCard A.card,I.biUnion D₀.block∈D₀.family H := by
      intro I h
      obtain ⟨s,e⟩ := mem_powersetCard.mp h
      have same := eq_of_subset_of_card_le s e.ge
      rw [same]
      exact D₀.family_generator H A a
    obtain ⟨z,za,good⟩ := cardinalityWeighted_forced_complete_tied_layer (D₀.family H)
      A (card_pos.mp ap) D₀.block (fun x h => D₀.rep x (lift h))
      (fun x hx y hy n => D₀.separated (lift hx) (lift hy) n)
      A.card ap (by omega) (D₀.family_closed H) tied all
    exact ⟨z,on za,good⟩
  let J := H.erase (∅:Finset V)
  have jn : J.Nonempty := by
    obtain ⟨p,h⟩ := used
    obtain ⟨B,b,pb⟩ := mem_biUnion.mp h
    have n : B≠∅ := nonempty_iff_ne_empty.mp ⟨p,pb⟩
    exact ⟨B,mem_erase.mpr ⟨n,b⟩⟩
  have jr : ∀ A∈J,A.card=3 := by
    intro A a
    obtain ⟨ne,ah⟩ := mem_erase.mp a
    have h := rank A ah
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    have notSmall : ¬ A.card≤2 := fun k => low ⟨A,ah,pos,k⟩
    omega
  have sub : J.biUnion id⊆H.biUnion id := by
    intro x xj
    obtain ⟨A,a,xa⟩ := mem_biUnion.mp xj
    exact mem_biUnion.mpr ⟨A,(mem_erase.mp a).2,xa⟩
  obtain ⟨z,zj,w⟩ := cardinalityWeighted_tied_generated_triples D₀ J (sub.trans subH) jn jr
  have eq : D₀.family J=D₀.family H := by
    unfold TiedExpansion.family
    rw [generatedFamily_erase_empty]
  exact ⟨z,sub zj,eq ▸ w⟩

/-- The same result stated as a family generated by expanded
sets, with its witness in the actual support. -/
theorem cardinalityWeighted_generated_three_block_images
    (D₀ : TiedExpansion V) (H : Finset (Finset V)) (subH : H.biUnion id⊆D₀.index)
    (used : (H.biUnion id).Nonempty) (rank : ∀ A∈H,A.card≤3) :
    ∃ z∈(H.image D₀.expand).biUnion id,0≤score (generatedFamily (H.image D₀.expand)) z := by
  obtain ⟨z,zH,good⟩ := cardinalityWeighted_generated_at_most_three_tied_blocks D₀ H subH used rank
  rw [D₀.family_eq_generated_images] at good
  obtain ⟨A,a,zA⟩ := mem_biUnion.mp zH
  exact ⟨z,mem_biUnion.mpr ⟨D₀.expand A,mem_image_of_mem _ a,
    mem_biUnion.mpr ⟨z,zA,D₀.rep z (subH (mem_biUnion.mpr ⟨A,a,zA⟩))⟩⟩,good⟩

#print axioms cardinalityWeighted_tied_generated_triples
#print axioms cardinalityWeighted_generated_at_most_three_tied_blocks
#print axioms cardinalityWeighted_generated_three_block_images
end UnionClosedBoundary
