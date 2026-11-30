import CardinalityPathModule
import CardinalityTripleTriangleCriterion

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem triple_erase_vertex
    (A : Finset V) (p : V) (pA : p∈A) (cA : A.card=3) :
    ∃ x∈A,∃ y∈A,x≠y ∧ x≠p ∧ y≠p ∧ A={x,y,p} := by
  classical
  have c : (A.erase p).card=2 := by
    have h := card_erase_add_one pA
    omega
  obtain ⟨x,y,xy,e⟩ := card_eq_two.mp c
  have xm : x∈A.erase p := e.symm ▸ (by simp : x∈({x,y}:Finset V))
  have ym : y∈A.erase p := e.symm ▸ (by simp : y∈({x,y}:Finset V))
  obtain ⟨xp,xa⟩ := mem_erase.mp xm
  obtain ⟨yp,ya⟩ := mem_erase.mp ym
  refine ⟨x,xa,y,ya,xy,xp,yp,?_⟩
  calc
    A = insert p (A.erase p) := (insert_erase pA).symm
    _ = _ := by rw [e]; ext z; simp [or_comm,or_left_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- An induced path of three triples in a generating system of maximum
point multiplicity two gives a weighted witness on its local support. -/
theorem generated_path_of_degree_two
    (H : Finset (Finset V)) (A B C : Finset V)
    (a : A∈H) (b : B∈H) (c : C∈H)
    (ac : A.card=3) (bc : B.card=3) (cc : C.card=3)
    (ab : (A∩B).card=1) (bi : (B∩C).card=1) (sep : Disjoint A C)
    (freq : ∀ p : V,(H.filter (fun D => p∈D)).card≤2) :
    ∃ w∈A∪B∪C,0≤score (generatedFamily H) w := by
  classical
  obtain ⟨p,hp⟩ := card_eq_one.mp ab
  obtain ⟨q,hq⟩ := card_eq_one.mp bi
  obtain ⟨pA,pB⟩ := mem_inter.mp (hp.symm ▸ mem_singleton_self p)
  obtain ⟨qB,qC⟩ := mem_inter.mp (hq.symm ▸ mem_singleton_self q)
  have pq : p≠q := fun e => disjoint_left.mp sep pA (e.symm ▸ qC)
  obtain ⟨x,xA,y,yA,xy,xp,yp,hA⟩ := triple_erase_vertex A p pA ac
  obtain ⟨z,zB,zp,zq,hB⟩ := triple_has_third_point B p q pB qB pq bc
  obtain ⟨u,uC,v,vC,uv,uq,vq,hC⟩ := triple_erase_vertex C q qC cc
  have xB : x∉B := fun h => xp (mem_singleton.mp (hp ▸ mem_inter.mpr ⟨xA,h⟩))
  have yB : y∉B := fun h => yp (mem_singleton.mp (hp ▸ mem_inter.mpr ⟨yA,h⟩))
  have uB : u∉B := fun h => uq (mem_singleton.mp (hq ▸ mem_inter.mpr ⟨h,uC⟩))
  have vB : v∉B := fun h => vq (mem_singleton.mp (hq ▸ mem_inter.mpr ⟨h,vC⟩))
  have xz : x≠z := fun e => xB (e.symm ▸ zB)
  have yz : y≠z := fun e => yB (e.symm ▸ zB)
  have zu : z≠u := fun e => uB (e ▸ zB)
  have zv : z≠v := fun e => vB (e ▸ zB)
  have cross (i j : V) (ia : i∈A) (jc : j∈C) : i≠j :=
    fun e => disjoint_left.mp sep ia (e.symm ▸ jc)
  have xu := cross x u xA uC
  have xv := cross x v xA vC
  have xq := cross x q xA qC
  have yu := cross y u yA uC
  have yv := cross y v yA vC
  have yq := cross y q yA qC
  have pu := cross p u pA uC
  have pv := cross p v pA vC
  have nAB : A≠B := fun e => xB (e ▸ xA)
  have nBC : B≠C := fun e => uB (e.symm ▸ uC)
  let label : Fin 7→V
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => u
    | 4 => v
    | 5 => p
    | _ => q
  let f : Fin 7 ↪ V := ⟨label,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [label,xy,xz,xu,xv,xp,xq,yz,yu,yv,yp,yq,
      zu,zv,zp,zq,uv,pu,pv,uq,vq,pq,Ne.symm xy,Ne.symm xz,
      Ne.symm xu,Ne.symm xv,Ne.symm xp,Ne.symm xq,Ne.symm yz,Ne.symm yu,Ne.symm yv,Ne.symm yp,Ne.symm yq,Ne.symm zu,Ne.symm zv,Ne.symm zp,
      Ne.symm zq,Ne.symm uv,Ne.symm pu,Ne.symm pv,Ne.symm uq,Ne.symm vq,Ne.symm pq] at h ⊢⟩
  let E := H\({A,B,C}:Finset (Finset V))
  have privatePoint (D : Finset V) (d : D∈E) : p∉D ∧ q∉D := by
    obtain ⟨dh,dn⟩ := mem_sdiff.mp d
    have na : D≠A := fun h => dn (by simp [h])
    have nb : D≠B := fun h => dn (by simp [h])
    have nc : D≠C := fun h => dn (by simp [h])
    exact ⟨third_member_avoids_double_point H p A B D a b dh nAB na nb pA pB (freq p),
      third_member_avoids_double_point H q B C D b c dh nBC nb nc qB qC (freq q)⟩
  have Amap : ({0,1,5}:Finset (Fin 7)).map f=A := by
    rw [map_insert,map_insert,map_singleton]
    exact hA.symm
  have Bmap : ({2,5,6}:Finset (Fin 7)).map f=B := by
    rw [map_insert,map_insert,map_singleton]
    exact hB.symm
  have Cmap : ({3,4,6}:Finset (Fin 7)).map f=C := by
    rw [map_insert,map_insert,map_singleton]
    exact hC.symm
  have gm : pathModuleGenerators=({{0,1,5},{2,5,6},{3,4,6}}:Finset (Finset (Fin 7))) := by decide
  have rewriteH : E∪familyMap f pathModuleGenerators=H := by
    have e : familyMap f pathModuleGenerators=({A,B,C}:Finset (Finset V)) := by
      ext D
      simp [mem_familyMap,gm,Amap,Bmap,Cmap,eq_comm]
    rw [e]
    apply sdiff_union_of_subset
    intro D d
    simp only [mem_insert,mem_singleton] at d
    rcases d with rfl|rfl|rfl <;> assumption
  have outside (D : Finset V) (d : D∈E) :
      D∩((univ:Finset (Fin 7)).map f)⊆pathModuleGates.map f := by
    intro w hw
    obtain ⟨dw,mw⟩ := mem_inter.mp hw
    obtain ⟨i,_,rfl⟩ := mem_map.mp mw
    have no := privatePoint D d
    fin_cases i
    · exact mem_map.mpr ⟨0,by decide,rfl⟩
    · exact mem_map.mpr ⟨1,by decide,rfl⟩
    · exact mem_map.mpr ⟨2,by decide,rfl⟩
    · exact mem_map.mpr ⟨3,by decide,rfl⟩
    · exact mem_map.mpr ⟨4,by decide,rfl⟩
    · exact False.elim (no.1 dw)
    · exact False.elim (no.2 dw)
  obtain ⟨w,hw,scoreW⟩ := generated_private_path_has_weighted_witness f E outside
  rw [rewriteH] at scoreW
  refine ⟨w,?_,scoreW⟩
  obtain ⟨i,_,rfl⟩ := mem_map.mp hw
  fin_cases i
  · exact mem_union_left _ (mem_union_left _ xA)
  · exact mem_union_left _ (mem_union_left _ yA)
  · exact mem_union_left _ (mem_union_right _ zB)
  · exact mem_union_right _ uC
  · exact mem_union_right _ vC
  · exact mem_union_left _ (mem_union_left _ pA)
  · exact mem_union_right _ qC

#print axioms generated_path_of_degree_two
end UnionClosedBoundary
