import CardinalityTriangleModule
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem triple_has_third_point
    (A : Finset V) (p q : V) (pA : p∈A) (qA : q∈A) (ne : p≠q) (cA : A.card=3) :
    ∃ x∈A,x≠p ∧ x≠q ∧ A={x,p,q} := by
  classical
  have found : ∃ x∈A,x≠p ∧ x≠q := by
    by_contra! notFound
    have sub : A⊆({p,q}:Finset V) := by
      intro x h
      rcases eq_or_ne x p with e|e
      · simp [e]
      · simp [notFound x h e]
    have n := card_le_card sub
    have two : ({p,q}:Finset V).card=2 := by simp [card_insert_of_notMem,ne]
    omega
  obtain ⟨x,xA,xp,xq⟩ := found
  refine ⟨x,xA,xp,xq,?_⟩
  have sub : ({x,p,q}:Finset V)⊆A := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> assumption
  have three : ({x,p,q}:Finset V).card=3 := by
    simp [card_insert_of_notMem,ne,xp,xq]
  exact (eq_of_subset_of_card_le sub (by omega)).symm

theorem third_member_avoids_double_point
    (H : Finset (Finset V)) (p : V) (A B C : Finset V)
    (a : A∈H) (b : B∈H) (c : C∈H)
    (ab : A≠B) (ca : C≠A) (cb : C≠B) (pa : p∈A) (pb : p∈B)
    (freq : (H.filter (fun D => p∈D)).card≤2) :
    p∉C := by
  intro pc
  have sub : ({A,B,C}:Finset (Finset V))⊆H.filter (fun D => p∈D) := by
    intro D d
    simp only [mem_insert,mem_singleton] at d
    rcases d with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨a,pa⟩
    · exact mem_filter.mpr ⟨b,pb⟩
    · exact mem_filter.mpr ⟨c,pc⟩
  have h := card_le_card sub
  have three : ({A,B,C}:Finset (Finset V)).card=3 := by
    simp [card_insert_of_notMem,ab,Ne.symm ca,Ne.symm cb]
  omega

set_option maxHeartbeats 1000000 in
/-- In a generating family with at most two occurrences of each point,
three pairwise singly-intersecting triples with empty triple
intersection force a witness at a pairwise intersection point. -/
theorem generated_triangle_of_degree_two
    (H : Finset (Finset V)) (A B C : Finset V)
    (a : A∈H) (b : B∈H) (c : C∈H)
    (ac : A.card=3) (bc : B.card=3) (cc : C.card=3)
    (ab : (A∩B).card=1) (bi : (B∩C).card=1) (ci : (C∩A).card=1)
    (empty : (A∩B)∩C=∅)
    (freq : ∀ p : V,(H.filter (fun D => p∈D)).card≤2) :
    ∃ w∈(A∩B)∪(B∩C)∪(C∩A),0≤score (generatedFamily H) w := by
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
  obtain ⟨w,hw,scoreW⟩ := generated_private_triangle_has_weighted_witness f E outside
  rw [rewriteH] at scoreW
  refine ⟨w,?_,scoreW⟩
  obtain ⟨i,ic,rfl⟩ := mem_map.mp hw
  fin_cases i
  · exact False.elim ((by decide : (0:Fin 6)∉triangleModuleCore) ic)
  · exact False.elim ((by decide : (1:Fin 6)∉triangleModuleCore) ic)
  · exact False.elim ((by decide : (2:Fin 6)∉triangleModuleCore) ic)
  · exact mem_union_left _ (mem_union_left _ pAB)
  · exact mem_union_left _ (mem_union_right _ qBC)
  · exact mem_union_right _ rCA

#print axioms generated_triangle_of_degree_two
end UnionClosedBoundary
