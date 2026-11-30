import CardinalityGeneratedTiedExpansion
import CardinalityTiedPathBoard
import CardinalityTiedTriangleBoard

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem generated_tied_path_of_degree_two
    (D₀ : TiedExpansion V) (H : Finset (Finset V)) (subH : H.biUnion id⊆D₀.index)
    (A B C : Finset V)
    (a : A∈H) (b : B∈H) (c : C∈H)
    (ac : A.card=3) (bc : B.card=3) (cc : C.card=3)
    (ab : (A∩B).card=1) (bi : (B∩C).card=1) (sep : Disjoint A C)
    (freq : ∀ p : V,(H.filter (fun D => p∈D)).card≤2) :
    ∃ w∈A∪B∪C,0≤score (D₀.family H) w := by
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
  have pointOn (i : Fin 7) : f i∈A∪B∪C := by
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ xA)
    · exact mem_union_left _ (mem_union_left _ yA)
    · exact mem_union_left _ (mem_union_right _ zB)
    · exact mem_union_right _ uC
    · exact mem_union_right _ vC
    · exact mem_union_left _ (mem_union_left _ pA)
    · exact mem_union_right _ qC
  have eD (i : Fin 7) : f i∈D₀.index := by
    apply subH
    rcases mem_union.mp (pointOn i) with left|right
    · rcases mem_union.mp left with h|h
      · exact mem_biUnion.mpr ⟨A,a,h⟩
      · exact mem_biUnion.mpr ⟨B,b,h⟩
    · exact mem_biUnion.mpr ⟨C,c,right⟩
  have hsub : (E∪familyMap f pathModuleGenerators).biUnion id⊆D₀.index := by
    rw [rewriteH]
    exact subH
  obtain ⟨w,hw,scoreW⟩ := generated_tied_private_module_on_board D₀ f E
    pathModuleGenerators pathModuleGates privatePathWeights 0 (by decide) eD hsub outside privatePath_tied_board_law
  rw [rewriteH] at scoreW
  obtain ⟨i,_,rfl⟩ := mem_map.mp hw
  exact ⟨f i,pointOn i,scoreW⟩

#print axioms generated_tied_path_of_degree_two

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem generated_tied_triangle_of_degree_two
    (D₀ : TiedExpansion V) (H : Finset (Finset V)) (subH : H.biUnion id⊆D₀.index)
    (A B C : Finset V)
    (a : A∈H) (b : B∈H) (c : C∈H)
    (ac : A.card=3) (bc : B.card=3) (cc : C.card=3)
    (ab : (A∩B).card=1) (bi : (B∩C).card=1) (ci : (C∩A).card=1)
    (empty : (A∩B)∩C=∅)
    (freq : ∀ p : V,(H.filter (fun D => p∈D)).card≤2) :
    ∃ w∈A∪B∪C,0≤score (D₀.family H) w := by
  classical
  obtain ⟨p,hp⟩ := card_eq_one.mp ab
  obtain ⟨q,hq⟩ := card_eq_one.mp bi
  obtain ⟨r,hr⟩ := card_eq_one.mp ci
  have pAB : p∈A∩B := hp.symm ▸ mem_singleton_self p
  have qBC : q∈B∩C := hq.symm ▸ mem_singleton_self q
  have rCA : r∈C∩A := hr.symm ▸ mem_singleton_self r
  obtain ⟨pA,pB⟩ := mem_inter.mp pAB
  obtain ⟨qB,qC⟩ := mem_inter.mp qBC
  obtain ⟨rC,rA⟩ := mem_inter.mp rCA
  have no (v : V) (vA : v∈A) (vB : v∈B) (vC : v∈C) : False := by
    have h : v∈(A∩B)∩C := mem_inter.mpr ⟨mem_inter.mpr ⟨vA,vB⟩,vC⟩
    rw [empty] at h
    exact notMem_empty v h
  have pq : p≠q := fun e => no p pA pB (e.symm ▸ qC)
  have qr : q≠r := fun e => no q (e.symm ▸ rA) qB qC
  have rp : r≠p := fun e => no r rA (e.symm ▸ pB) rC
  obtain ⟨x,xA,xp,xr,hA⟩ := triple_has_third_point A p r pA rA rp.symm ac
  obtain ⟨y,yB,yp,yq,hB⟩ := triple_has_third_point B p q pB qB pq bc
  obtain ⟨z,zC,zq,zr,hC⟩ := triple_has_third_point C q r qC rC qr cc
  have xB : x∉B := fun h => xp (mem_singleton.mp (hp ▸ mem_inter.mpr ⟨xA,h⟩))
  have xC : x∉C := fun h => xr (mem_singleton.mp (hr ▸ mem_inter.mpr ⟨h,xA⟩))
  have yA : y∉A := fun h => yp (mem_singleton.mp (hp ▸ mem_inter.mpr ⟨h,yB⟩))
  have yC : y∉C := fun h => yq (mem_singleton.mp (hq ▸ mem_inter.mpr ⟨yB,h⟩))
  have zA : z∉A := fun h => zr (mem_singleton.mp (hr ▸ mem_inter.mpr ⟨zC,h⟩))
  have zB : z∉B := fun h => zq (mem_singleton.mp (hq ▸ mem_inter.mpr ⟨h,zC⟩))
  have distinctAB : A≠B := fun e => xB (e ▸ xA)
  have distinctBC : B≠C := fun e => yC (e ▸ yB)
  have distinctCA : C≠A := fun e => zA (e ▸ zC)
  have xy : x≠y := fun e => xB (e.symm ▸ yB)
  have xz : x≠z := fun e => xC (e.symm ▸ zC)
  have yz : y≠z := fun e => yC (e.symm ▸ zC)
  have xq : x≠q := fun e => xB (e.symm ▸ qB)
  have yr : y≠r := fun e => yA (e.symm ▸ rA)
  have zp : z≠p := fun e => zA (e.symm ▸ pA)
  let label : Fin 6→V
    | 0 => x
    | 1 => y
    | 2 => z
    | 3 => p
    | 4 => q
    | _ => r
  let f : Fin 6 ↪ V := ⟨label,by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [label,xy,xz,yz,xp,xq,xr,yp,yq,yr,zp,zq,zr,pq,qr,rp,Ne.symm xy,Ne.symm xz,Ne.symm yz,Ne.symm xp,Ne.symm xq,
        Ne.symm xr,Ne.symm yp,Ne.symm yq,Ne.symm yr,Ne.symm zp,Ne.symm zq,
        Ne.symm zr,Ne.symm pq,Ne.symm qr,Ne.symm rp] at h ⊢⟩
  let E := H\({A,B,C}:Finset (Finset V))
  have privatePoint (D : Finset V) (d : D∈E) : p∉D ∧ q∉D ∧ r∉D := by
    obtain ⟨dh,dn⟩ := mem_sdiff.mp d
    have na : D≠A := fun h => dn (by simp [h])
    have nb : D≠B := fun h => dn (by simp [h])
    have nc : D≠C := fun h => dn (by simp [h])
    exact ⟨third_member_avoids_double_point H p A B D a b dh distinctAB na nb pA pB (freq p),
      third_member_avoids_double_point H q B C D b c dh distinctBC nb nc qB qC (freq q),
      third_member_avoids_double_point H r C A D c a dh distinctCA nc na rC rA (freq r)⟩
  have byMap : familyMap f triangleModuleGenerators=({A,B,C}:Finset (Finset V)) := by
    have fa : ({0,3,5}:Finset (Fin 6)).map f=A := by
      rw [map_insert,map_insert,map_singleton]
      exact hA.symm
    have fb : ({1,3,4}:Finset (Fin 6)).map f=B := by
      rw [map_insert,map_insert,map_singleton]
      exact hB.symm
    have fc : ({2,4,5}:Finset (Fin 6)).map f=C := by
      rw [map_insert,map_insert,map_singleton]
      exact hC.symm
    ext D
    simp [mem_familyMap,triangleModuleGenerators,fa,fb,fc,eq_comm]
  have rewriteH : E∪familyMap f triangleModuleGenerators=H := by
    rw [byMap]
    apply sdiff_union_of_subset
    intro D d
    simp only [mem_insert,mem_singleton] at d
    rcases d with rfl|rfl|rfl <;> assumption
  have outside (D : Finset V) (d : D∈E) :
      D∩((univ:Finset (Fin 6)).map f)⊆triangleModuleGates.map f := by
    intro w hw
    obtain ⟨dw,mw⟩ := mem_inter.mp hw
    obtain ⟨i,_,rfl⟩ := mem_map.mp mw
    have no := privatePoint D d
    fin_cases i
    · exact mem_map.mpr ⟨0,by decide,rfl⟩
    · exact mem_map.mpr ⟨1,by decide,rfl⟩
    · exact mem_map.mpr ⟨2,by decide,rfl⟩
    · exact False.elim (no.1 dw)
    · exact False.elim (no.2.1 dw)
    · exact False.elim (no.2.2 dw)
  have pointOn (i : Fin 6) : f i∈A∪B∪C := by
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ xA)
    · exact mem_union_left _ (mem_union_right _ yB)
    · exact mem_union_right _ zC
    · exact mem_union_left _ (mem_union_left _ pA)
    · exact mem_union_left _ (mem_union_right _ qB)
    · exact mem_union_right _ rC
  have seedsEq : privateTriangleModuleGenerators=triangleModuleGenerators := by decide
  have gatesEq : privateTriangleModuleGates=triangleModuleGates := by decide
  rw [←seedsEq] at rewriteH
  rw [←gatesEq] at outside
  have eD (i : Fin 6) : f i∈D₀.index := by
    apply subH
    rcases mem_union.mp (pointOn i) with left|right
    · rcases mem_union.mp left with h|h
      · exact mem_biUnion.mpr ⟨A,a,h⟩
      · exact mem_biUnion.mpr ⟨B,b,h⟩
    · exact mem_biUnion.mpr ⟨C,c,right⟩
  have hsub : (E∪familyMap f privateTriangleModuleGenerators).biUnion id⊆D₀.index := by
    rw [rewriteH]
    exact subH
  obtain ⟨w,hw,scoreW⟩ := generated_tied_private_module_on_board D₀ f E
    privateTriangleModuleGenerators privateTriangleModuleGates privateTriangleWeights 3 (by decide) eD hsub outside privateTriangle_tied_board_law
  rw [rewriteH] at scoreW
  obtain ⟨i,_,rfl⟩ := mem_map.mp hw
  exact ⟨f i,pointOn i,scoreW⟩

#print axioms generated_tied_triangle_of_degree_two

end UnionClosedBoundary
