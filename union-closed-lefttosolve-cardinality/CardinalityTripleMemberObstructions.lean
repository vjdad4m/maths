import CardinalityTwoAdditionalLocalForcings
import CardinalityRankThree

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 1000000 in
/-- Linear triangles of member triples are forbidden in a weighted
counterexample, whether their intersection points are private or not. -/
theorem cardinalityWeighted_three_linear_triple_members
    (F : Finset (Finset V)) (A B C : Finset V)
    (a : A∈F) (b : B∈F) (c : C∈F)
    (ac : A.card=3) (bc : B.card=3) (cc : C.card=3)
    (ab : (A∩B).card=1) (bi : (B∩C).card=1) (ci : (C∩A).card=1)
    (empty : (A∩B)∩C=∅) (cl : ∀ A∈F,∀ B∈F,A∪B∈F) :
    ∃ z∈A∪B∪C,0≤score F z := by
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

  have has (Q : Finset (Fin 6)) (h : Q∈triangleModuleGenerators) : Q.map f∈F := by
    have q : Q.map f∈familyMap f triangleModuleGenerators := mem_familyMap.mpr ⟨Q,h,rfl⟩
    rw [byMap] at q
    simp only [mem_insert,mem_singleton] at q
    rcases q with hh|hh|hh
    · exact hh.symm ▸ a
    · exact hh.symm ▸ b
    · exact hh.symm ▸ c
  obtain ⟨w,u,g⟩ := cardinalityWeighted_linear_triangle_members F f cl has
  refine ⟨w,?_,g⟩
  obtain ⟨i,_,rfl⟩ := mem_map.mp u
  fin_cases i
  · exact mem_union_left _ (mem_union_left _ xA)
  · exact mem_union_left _ (mem_union_right _ yB)
  · exact mem_union_right _ zC
  · exact mem_union_left _ (mem_union_left _ pA)
  · exact mem_union_left _ (mem_union_right _ qB)
  · exact mem_union_right _ rC

/-- In a weighted counterexample, the family of all three-element
members has point multiplicity at most two. -/
theorem counterexample_triple_member_multiplicity_two
    (F : Finset (Finset V))
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (none : ∀ x∈F.biUnion id,score F x<0) :
    ∀ p : V,((F.filter (fun A => A.card=3)).filter (fun A => p∈A)).card≤2 := by
  classical
  intro p
  by_contra! bad
  let S := (F.filter (fun A => A.card=3)).filter (fun A => p∈A)
  have atLeast : 3≤S.card := bad
  obtain ⟨G,sg,gc⟩ := exists_subset_card_eq atLeast
  let f : Fin 3 ≃ ↥G := Fintype.equivOfCardEq (by simpa using gc.symm)
  let T (i : Fin 3) := (f i).val
  have row (i : Fin 3) := mem_filter.mp (sg (f i).property)
  have inF (i : Fin 3) : T i∈F := (mem_filter.mp (row i).1).1
  have rank (i : Fin 3) : (T i).card=3 := (mem_filter.mp (row i).1).2
  have common (i : Fin 3) : p∈T i := (row i).2
  have ij : Function.Injective T := fun _ _ h => f.injective (Subtype.ext h)
  obtain ⟨w,wt,g⟩ := cardinalityWeighted_three_common_triple_members F T inF rank ij p common cl
  obtain ⟨i,_,wi⟩ := mem_biUnion.mp wt
  exact (not_lt_of_ge g) (none w (mem_biUnion.mpr ⟨T i,inF i,wi⟩))

#print axioms cardinalityWeighted_three_linear_triple_members
#print axioms counterexample_triple_member_multiplicity_two
end UnionClosedBoundary
