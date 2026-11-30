import CardinalityUntiedFramedJoin
import CardinalityGeneratedTwoGate
import CardinalityTwoPetalCore
import CardinalityTriplePathCriterion

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem have_gate_witness_in_generator
    (H : Finset (Finset V)) (A : Finset V) (a : A∈H) (x y : V)
    (xA : x∈A) (yA : y∈A)
    (out : ∃ z∈({x,y}:Finset V),0≤score (generatedFamily H) z) :
    ∃ z∈H.biUnion id,0≤score (generatedFamily H) z := by
  obtain ⟨z,zp,h⟩ := out
  have za : z∈A := by
    simp only [mem_insert,mem_singleton] at zp
    rcases zp with rfl|rfl <;> assumption
  exact ⟨z,mem_biUnion.mpr ⟨A,a,za⟩,h⟩

/-- The cardinality-weighted union-closed inequality for every
nonempty system of generating triples in which no point belongs to
more than two generators, at arbitrary ground-set size. -/
theorem cardinalityWeighted_generated_triples_multiplicity_two
    (H : Finset (Finset V)) (hN : H.Nonempty)
    (triples : ∀ A∈H,A.card=3)
    (freq : ∀ p : V,(H.filter (fun D => p∈D)).card≤2) :
    ∃ z∈H.biUnion id,0≤score (generatedFamily H) z := by
  classical
  by_cases privatePoint : ∃ A∈H,∃ p∈A,∀ B∈H,B≠A→p∉B
  · obtain ⟨A,a,p,pa,priv⟩ := privatePoint
    obtain ⟨x,xa,y,ya,xy,_,_,shape⟩ := triple_erase_vertex A p pa (triples A a)
    apply have_gate_witness_in_generator H A a x y xa ya
    apply generated_two_gate_has_weighted_witness H A a x y xy xa ya
    intro B b
    by_cases eq : B=A
    · exact Or.inr (eq.symm ▸ Subset.rfl)
    · left
      intro z m
      obtain ⟨zb,za⟩ := mem_inter.mp m
      rw [shape] at za
      simp only [mem_insert,mem_singleton] at za ⊢
      rcases za with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (priv B b eq zb)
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
    have kN : K.Nonempty := card_pos.mp (by change 0<(A∩B).card; omega)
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
    obtain ⟨z,zxy,good⟩ := generated_two_petal_private_core H K x y xy xK yK kN
      (ae.symm ▸ a) (be.symm ▸ b) clean
    refine ⟨z,?_,good⟩
    simp only [mem_insert,mem_singleton] at zxy
    rcases zxy with rfl|rfl
    · exact mem_biUnion.mpr ⟨A,a,xA⟩
    · exact mem_biUnion.mpr ⟨B,b,yB⟩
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
  · obtain ⟨z,hs,good⟩ := generated_path_of_degree_two H A B C a b c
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
    obtain ⟨z,hs,good⟩ := generated_triangle_of_degree_two H A B C a b c
      (triples A a) bc (triples C c) abi bci cai none freq
    refine ⟨z,?_,good⟩
    rcases mem_union.mp hs with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_biUnion.mpr ⟨A,a,(mem_inter.mp h).1⟩
      · exact mem_biUnion.mpr ⟨B,b,(mem_inter.mp h).1⟩
    · exact mem_biUnion.mpr ⟨C,c,(mem_inter.mp h).1⟩

theorem generatedFamily_erase_empty (H : Finset (Finset V)) :
    generatedFamily (H.erase ∅)=generatedFamily H := by
  classical
  apply Subset.antisymm (generatedFamily_mono (erase_subset _ _))
  intro A a
  obtain ⟨S,sm,rfl⟩ := mem_generatedFamily.mp a
  have sub : S.erase ∅⊆H.erase ∅ := by
    intro D d
    obtain ⟨ne,ds⟩ := mem_erase.mp d
    exact mem_erase.mpr ⟨ne,sm ds⟩
  refine mem_generatedFamily.mpr ⟨S.erase ∅,sub,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨D,d,xD⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨D,(mem_erase.mp d).2,xD⟩
  · intro h
    obtain ⟨D,d,xD⟩ := mem_biUnion.mp h
    have n : D≠∅ := nonempty_iff_ne_empty.mp ⟨x,xD⟩
    exact mem_biUnion.mpr ⟨D,mem_erase.mpr ⟨n,d⟩,xD⟩

/-- It suffices to handle the subfamily of three-element generators.
Small generators are either harmless empty sets or yield a witness. -/
theorem cardinalityWeighted_generated_rank_three_reduce
    (H : Finset (Finset V)) (hused : (H.biUnion id).Nonempty)
    (rank : ∀ A∈H,A.card≤3)
    (tripleLaw : ∀ J : Finset (Finset V),J⊆H → J.Nonempty →
      (∀ A∈J,A.card=3) → ∃ z∈J.biUnion id,0≤score (generatedFamily J) z) :
    ∃ z∈H.biUnion id,0≤score (generatedFamily H) z := by
  classical
  by_cases singleton : ∃ A∈H,A.card=1
  · obtain ⟨A,a,one⟩ := singleton
    obtain ⟨x,eq⟩ := card_eq_one.mp one
    have xa : x∈A := eq.symm ▸ mem_singleton_self x
    have hF : ({x}:Finset V)∈generatedFamily H := eq ▸ generatedFamily_contains a
    refine ⟨x,mem_biUnion.mpr ⟨A,a,xa⟩,?_⟩
    apply score_nonnegative_of_monotone_completion (generatedFamily H) x (insert x)
    · intro B b _
      have y := generatedFamily_closed H B b {x} hF
      refine ⟨?_,mem_insert_self _ _⟩
      have re : B∪{x}=insert x B := by ext z; simp
      exact re ▸ y
    · intro B _ _
      exact subset_insert _ _
    · intro B _ C _ bx cx e
      have h := congrArg (fun U : Finset V => U.erase x) e
      simpa [bx,cx] using h
  by_cases pair : ∃ A∈H,A.card=2
  · obtain ⟨A,a,two⟩ := pair
    obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp two
    have xA : x∈A := eq.symm ▸ mem_insert_self _ _
    have yA : y∈A := eq.symm ▸ mem_insert_of_mem (mem_singleton_self y)
    apply have_gate_witness_in_generator H A a x y xA yA
    apply generated_two_gate_has_weighted_witness H A a x y xy xA yA
    intro B _
    exact Or.inl (eq ▸ inter_subset_right)
  let J := H.erase (∅:Finset V)
  have jn : J.Nonempty := by
    obtain ⟨p,h⟩ := hused
    obtain ⟨B,b,pb⟩ := mem_biUnion.mp h
    have n : B≠∅ := nonempty_iff_ne_empty.mp ⟨p,pb⟩
    exact ⟨B,mem_erase.mpr ⟨n,b⟩⟩
  have jr : ∀ A∈J,A.card=3 := by
    intro A a
    obtain ⟨ne,ah⟩ := mem_erase.mp a
    have h := rank A ah
    have low := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    have one : A.card≠1 := fun x => singleton ⟨A,ah,x⟩
    have two : A.card≠2 := fun x => pair ⟨A,ah,x⟩
    omega
  obtain ⟨z,zm,good⟩ := tripleLaw J (erase_subset _ _) jn jr
  obtain ⟨B,b,zb⟩ := mem_biUnion.mp zm
  exact ⟨z,mem_biUnion.mpr ⟨B,(mem_erase.mp b).2,zb⟩,generatedFamily_erase_empty H ▸ good⟩

/-- The rank-at-most-three version allows empty, singleton, and pair
generators as well. The system must use at least one point. -/
theorem cardinalityWeighted_generated_rank_three_multiplicity_two
    (H : Finset (Finset V)) (hused : (H.biUnion id).Nonempty)
    (rank : ∀ A∈H,A.card≤3)
    (freq : ∀ p : V,(H.filter (fun D => p∈D)).card≤2) :
    ∃ z∈H.biUnion id,0≤score (generatedFamily H) z := by
  apply cardinalityWeighted_generated_rank_three_reduce H hused rank
  intro J sub jn jr
  exact cardinalityWeighted_generated_triples_multiplicity_two J jn jr
    (fun p => (card_le_card (filter_subset_filter _ sub)).trans (freq p))

#print axioms cardinalityWeighted_generated_triples_multiplicity_two
#print axioms cardinalityWeighted_generated_rank_three_multiplicity_two
end UnionClosedBoundary
