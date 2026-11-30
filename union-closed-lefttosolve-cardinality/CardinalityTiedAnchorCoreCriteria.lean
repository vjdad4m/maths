import CardinalityGeneratedTiedExpansion
import CardinalityTiedAnchorBoard
import CardinalityTiedDoubleBoard

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 1500000 in
theorem generated_tied_private_anchor
    (D₀ : TiedExpansion V) (H : Finset (Finset V)) (subH : H.biUnion id⊆D₀.index)
    (A : Finset V) (a : A∈H) (x y p : V) (xy : x≠y) (xp : x≠p) (yp : y≠p)
    (shape : A={x,y,p}) (privacy : ∀ B∈H,B≠A→p∉B) :
    ∃ z∈A,0≤score (D₀.family H) z := by
  classical
  let label : Fin 3→V
    | 0 => x
    | 1 => y
    | _ => p
  let f : Fin 3↪V := ⟨label,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [label,xy,xp,yp,xy.symm,xp.symm,yp.symm] at h ⊢⟩
  let E := H.erase A
  have on (i : Fin 3) : f i∈A := by
    change label i∈A
    rw [shape]
    fin_cases i <;> simp [label]
  have eD (i : Fin 3) : f i∈D₀.index := subH (mem_biUnion.mpr ⟨A,a,on i⟩)
  have specs : privateAnchorModuleGenerators=({{0,1,2}}:Finset (Finset (Fin 3))) := by decide
  have mapA : ({0,1,2}:Finset (Fin 3)).map f=A := by
    rw [map_insert,map_insert,map_singleton,shape]
    rfl
  have rewriteH : E∪familyMap f privateAnchorModuleGenerators=H := by
    have e : familyMap f privateAnchorModuleGenerators=({A}:Finset (Finset V)) := by
      ext B
      simp [mem_familyMap,specs,mapA,eq_comm]
    rw [e,union_singleton]
    exact insert_erase a
  have outside (B : Finset V) (b : B∈E) :
      B∩((univ:Finset (Fin 3)).map f)⊆privateAnchorModuleGates.map f := by
    intro z hz
    obtain ⟨zb,zm⟩ := mem_inter.mp hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp zm
    have ph := privacy B (mem_erase.mp b).2 (mem_erase.mp b).1
    fin_cases i
    · exact mem_map.mpr ⟨0,by decide,rfl⟩
    · exact mem_map.mpr ⟨1,by decide,rfl⟩
    · exact False.elim (ph zb)
  have hsub : (E∪familyMap f privateAnchorModuleGenerators).biUnion id⊆D₀.index := by rwa [rewriteH]
  obtain ⟨z,hz,s⟩ := generated_tied_private_module_on_board D₀ f E
    privateAnchorModuleGenerators privateAnchorModuleGates privateAnchorWeights 0 (by decide)
    eD hsub outside privateAnchor_tied_board_law
  rw [rewriteH] at s
  obtain ⟨i,_,rfl⟩ := mem_map.mp hz
  exact ⟨f i,on i,s⟩

set_option maxHeartbeats 1700000 in
theorem generated_tied_double_core
    (D₀ : TiedExpansion V) (H : Finset (Finset V)) (subH : H.biUnion id⊆D₀.index)
    (K : Finset V) (x y : V) (xy : x≠y) (xK : x∉K) (yK : y∉K) (two : K.card=2)
    (a : insert x K∈H) (b : insert y K∈H)
    (clean : ∀ D∈H,D≠insert x K→D≠insert y K→Disjoint D K) :
    ∃ z∈insert x K∪insert y K,0≤score (D₀.family H) z := by
  classical
  obtain ⟨p,q,pq,rfl⟩ := card_eq_two.mp two
  let A : Finset V := {x,p,q}
  let B : Finset V := {y,p,q}
  have xp : x≠p := fun r => xK (r.symm ▸ mem_insert_self _ _)
  have xq : x≠q := fun r => xK (r.symm ▸ mem_insert_of_mem (mem_singleton_self q))
  have yp : y≠p := fun r => yK (r.symm ▸ mem_insert_self _ _)
  have yq : y≠q := fun r => yK (r.symm ▸ mem_insert_of_mem (mem_singleton_self q))
  let label : Fin 4→V
    | 0 => x
    | 1 => y
    | 2 => p
    | _ => q
  let f : Fin 4↪V := ⟨label,by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [label,xy,xp,xq,yp,yq,pq,
      xy.symm,xp.symm,xq.symm,yp.symm,yq.symm,pq.symm] at h ⊢⟩
  let E := H\({A,B}:Finset (Finset V))
  have on (i : Fin 4) : f i∈A∪B := by
    change label i∈A∪B
    fin_cases i <;> simp [A,B,label]
  have eD (i : Fin 4) : f i∈D₀.index := by
    apply subH
    rcases mem_union.mp (on i) with h|h
    · exact mem_biUnion.mpr ⟨A,a,h⟩
    · exact mem_biUnion.mpr ⟨B,b,h⟩
  have spec : privateDoubleModuleGenerators=({{0,2,3},{1,2,3}}:Finset (Finset (Fin 4))) := by decide
  have am : ({0,2,3}:Finset (Fin 4)).map f=A := by rw [map_insert,map_insert,map_singleton]; rfl
  have bm : ({1,2,3}:Finset (Fin 4)).map f=B := by rw [map_insert,map_insert,map_singleton]; rfl
  have rewriteH : E∪familyMap f privateDoubleModuleGenerators=H := by
    have e : familyMap f privateDoubleModuleGenerators=({A,B}:Finset (Finset V)) := by
      ext W
      simp [mem_familyMap,spec,am,bm,eq_comm]
    rw [e]
    apply sdiff_union_of_subset
    intro W w
    rcases mem_insert.mp w with rfl|w
    · exact a
    · exact (mem_singleton.mp w).symm ▸ b
  have outside (W : Finset V) (w : W∈E) :
      W∩((univ:Finset (Fin 4)).map f)⊆privateDoubleModuleGates.map f := by
    intro z hz
    obtain ⟨zb,zm⟩ := mem_inter.mp hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp zm
    obtain ⟨wh,wn⟩ := mem_sdiff.mp w
    have wa : W≠A := fun e => wn (e.symm ▸ mem_insert_self _ _)
    have wb : W≠B := fun e => wn (e.symm ▸ mem_insert_of_mem (mem_singleton_self B))
    have c := clean W wh wa wb
    fin_cases i
    · exact mem_map.mpr ⟨0,by decide,rfl⟩
    · exact mem_map.mpr ⟨1,by decide,rfl⟩
    · exact False.elim (disjoint_left.mp c zb (mem_insert_self p _))
    · exact False.elim (disjoint_left.mp c zb (mem_insert_of_mem (mem_singleton_self q)))
  have hsub : (E∪familyMap f privateDoubleModuleGenerators).biUnion id⊆D₀.index := by rwa [rewriteH]
  obtain ⟨z,zq,s⟩ := generated_tied_private_module_on_board D₀ f E
    privateDoubleModuleGenerators privateDoubleModuleGates privateDoubleWeights 0 (by decide)
    eD hsub outside privateDouble_tied_board_law
  rw [rewriteH] at s
  obtain ⟨i,_,rfl⟩ := mem_map.mp zq
  exact ⟨f i,on i,s⟩

#print axioms generated_tied_private_anchor
#print axioms generated_tied_double_core
end UnionClosedBoundary
