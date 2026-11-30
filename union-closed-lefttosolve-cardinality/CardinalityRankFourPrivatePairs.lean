import CardinalityGeneratedTiedExpansion
import CardinalityTiedRankFourPairBoard

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
/-- If two rank-four generators share two points each of occurrence
multiplicity at most two, their shared core is private. Even if
the four remaining gates are freely reused, there is a witness.
All points here may stand for indivisible blocks of any size. -/
theorem cardinalityWeighted_tied_rank_four_private_pair
    (D₀ : TiedExpansion V) (H : Finset (Finset V)) (subH : H.biUnion id⊆D₀.index)
    (A B : Finset V) (a : A∈H) (b : B∈H) (ab : A≠B)
    (ar : A.card=4) (br : B.card=4) (meet : (A∩B).card=2)
    (freq : ∀ t∈A∩B,(H.filter (fun Q => t∈Q)).card≤2) :
    ∃ z∈A∪B,0≤score (D₀.family H) z := by
  classical
  obtain ⟨p,q,pq,core⟩ := card_eq_two.mp meet
  have ax : (A\B).card=2 := by
    have h := card_sdiff_add_card_inter A B
    omega
  have byy : (B\A).card=2 := by
    have h := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h
    omega
  obtain ⟨x,y,xy,left⟩ := card_eq_two.mp ax
  obtain ⟨u,v,uv,right⟩ := card_eq_two.mp byy
  have pK : p∈A∩B := core.symm ▸ mem_insert_self _ _
  have qK : q∈A∩B := core.symm ▸ mem_insert_of_mem (mem_singleton_self q)
  obtain ⟨pA,pB⟩ := mem_inter.mp pK
  obtain ⟨qA,qB⟩ := mem_inter.mp qK
  obtain ⟨xA,nxB⟩ := mem_sdiff.mp (left.symm ▸ mem_insert_self _ _)
  obtain ⟨yA,nyB⟩ := mem_sdiff.mp (left.symm ▸ mem_insert_of_mem (mem_singleton_self y))
  obtain ⟨uB,nuA⟩ := mem_sdiff.mp (right.symm ▸ mem_insert_self _ _)
  obtain ⟨vB,nvA⟩ := mem_sdiff.mp (right.symm ▸ mem_insert_of_mem (mem_singleton_self v))
  have px : p≠x := fun e => nxB (e ▸ pB)
  have py : p≠y := fun e => nyB (e ▸ pB)
  have pu : p≠u := fun e => nuA (e ▸ pA)
  have pv : p≠v := fun e => nvA (e ▸ pA)
  have qx : q≠x := fun e => nxB (e ▸ qB)
  have qy : q≠y := fun e => nyB (e ▸ qB)
  have qu : q≠u := fun e => nuA (e ▸ qA)
  have qv : q≠v := fun e => nvA (e ▸ qA)
  have xu : x≠u := fun e => nuA (e ▸ xA)
  have xv : x≠v := fun e => nvA (e ▸ xA)
  have yu : y≠u := fun e => nuA (e ▸ yA)
  have yv : y≠v := fun e => nvA (e ▸ yA)
  let label : Fin 6→V
    | 0 => p
    | 1 => q
    | 2 => x
    | 3 => y
    | 4 => u
    | _ => v
  let f : Fin 6↪V := ⟨label,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [label,pq,px,py,pu,pv,qx,qy,qu,qv,xy,xu,xv,yu,yv,uv,
      pq.symm,px.symm,py.symm,pu.symm,pv.symm,qx.symm,qy.symm,qu.symm,qv.symm,xy.symm,
      xu.symm,xv.symm,yu.symm,yv.symm,uv.symm] at h ⊢⟩
  let E := H\({A,B}:Finset (Finset V))
  have roots : privateRankFourPairModuleGenerators=
      ({{0,1,2,3},{0,1,4,5}}:Finset (Finset (Fin 6))) := by decide
  have aa : ({0,1,2,3}:Finset (Fin 6)).map f=A := by
    rw [map_insert,map_insert,map_insert,map_singleton]
    change ({p,q,x,y}:Finset V)=A
    rw [←sdiff_union_inter A B,left,core]
    ext z
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  have bb : ({0,1,4,5}:Finset (Fin 6)).map f=B := by
    rw [map_insert,map_insert,map_insert,map_singleton]
    change ({p,q,u,v}:Finset V)=B
    rw [←sdiff_union_inter B A,right,inter_comm B A,core]
    ext z
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  have rewriteH : E∪familyMap f privateRankFourPairModuleGenerators=H := by
    have e : familyMap f privateRankFourPairModuleGenerators=({A,B}:Finset (Finset V)) := by
      ext W
      simp [mem_familyMap,roots,aa,bb,eq_comm]
    rw [e]
    apply sdiff_union_of_subset
    intro W w
    rcases mem_insert.mp w with rfl|w
    · exact a
    · exact (mem_singleton.mp w).symm ▸ b
  have outside (W : Finset V) (w : W∈E) :
      W∩((univ:Finset (Fin 6)).map f)⊆privateRankFourPairModuleGates.map f := by
    intro z zz
    obtain ⟨zw,zt⟩ := mem_inter.mp zz
    obtain ⟨i,_,rfl⟩ := mem_map.mp zt
    obtain ⟨wh,wn⟩ := mem_sdiff.mp w
    have wa : W≠A := fun e => wn (e.symm ▸ mem_insert_self _ _)
    have wb : W≠B := fun e => wn (e.symm ▸ mem_insert_of_mem (mem_singleton_self B))
    have pn := third_member_avoids_double_point H p A B W a b wh ab wa wb pA pB (freq p pK)
    have qn := third_member_avoids_double_point H q A B W a b wh ab wa wb qA qB (freq q qK)
    fin_cases i
    · exact False.elim (pn zw)
    · exact False.elim (qn zw)
    · exact mem_map.mpr ⟨2,by decide,rfl⟩
    · exact mem_map.mpr ⟨3,by decide,rfl⟩
    · exact mem_map.mpr ⟨4,by decide,rfl⟩
    · exact mem_map.mpr ⟨5,by decide,rfl⟩
  have on (i : Fin 6) : f i∈A∪B := by
    fin_cases i
    · exact mem_union_left _ pA
    · exact mem_union_left _ qA
    · exact mem_union_left _ xA
    · exact mem_union_left _ yA
    · exact mem_union_right _ uB
    · exact mem_union_right _ vB
  have eD (i : Fin 6) : f i∈D₀.index := by
    apply subH
    rcases mem_union.mp (on i) with P|Q
    · exact mem_biUnion.mpr ⟨A,a,P⟩
    · exact mem_biUnion.mpr ⟨B,b,Q⟩
  have hsub : (E∪familyMap f privateRankFourPairModuleGenerators).biUnion id⊆D₀.index := by
    rwa [rewriteH]
  obtain ⟨z,zt,good⟩ := generated_tied_private_module_on_board D₀ f E
    privateRankFourPairModuleGenerators privateRankFourPairModuleGates privateRankFourPairWeights
    2 (by decide) eD hsub outside privateRankFourPair_tied_board_law
  rw [rewriteH] at good
  obtain ⟨i,_,rfl⟩ := mem_map.mp zt
  exact ⟨f i,on i,good⟩

#print axioms cardinalityWeighted_tied_rank_four_private_pair
end UnionClosedBoundary
