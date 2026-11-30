import CardinalityLocalModuleTransfer
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def setMapEmbedding (f : V ↪ W) : Finset V ↪ Finset W :=
  ⟨Finset.map f,Finset.map_injective f⟩

def familyMap (f : V ↪ W) (A : Finset (Finset V)) : Finset (Finset W) :=
  A.map (setMapEmbedding f)

omit [DecidableEq V] [DecidableEq W] in
theorem mem_familyMap {f : V ↪ W} {J : Finset (Finset V)} {A : Finset W} :
    A∈familyMap f J ↔ ∃ P∈J,P.map f=A := by
  exact mem_map

omit [DecidableEq V] in
private theorem preimage_subset_of_map
    (f : V ↪ W) (G : Finset V) (Q : Finset W) (sub : Q⊆G.map f) :
    ∃ P⊆G,P.map f=Q := by
  classical
  let P := G.filter (fun x => f x∈Q)
  refine ⟨P,filter_subset _ _,?_⟩
  ext y
  constructor
  · intro h
    obtain ⟨x,q,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp q).2
  · intro h
    obtain ⟨x,xG,ex⟩ := mem_map.mp (sub h)
    exact mem_map.mpr ⟨x,mem_filter.mpr ⟨xG,ex.symm ▸ h⟩,ex⟩

theorem familyMap_union_product (f : V ↪ W) (J M : Finset (Finset V)) :
    familyMap f (disjointFamilyProduct J M)=
      disjointFamilyProduct (familyMap f J) (familyMap f M) := by
  ext A
  constructor
  · intro a
    obtain ⟨P,h,rfl⟩ := mem_familyMap.mp a
    obtain ⟨B,b,C,c,rfl⟩ := mem_familyUnionProduct.mp h
    exact mem_familyUnionProduct.mpr ⟨B.map f,mem_familyMap.mpr ⟨B,b,rfl⟩,
      C.map f,mem_familyMap.mpr ⟨C,c,rfl⟩,(map_union B C).symm⟩
  · intro a
    obtain ⟨B,b,C,c,rfl⟩ := mem_familyUnionProduct.mp a
    obtain ⟨P,h,rfl⟩ := mem_familyMap.mp b
    obtain ⟨Q,k,rfl⟩ := mem_familyMap.mp c
    exact mem_familyMap.mpr ⟨P∪Q,mem_familyUnionProduct.mpr ⟨P,h,Q,k,rfl⟩,map_union P Q⟩

private theorem familyMap_biUnion (f : V ↪ W) (J : Finset (Finset V)) :
    (familyMap f J).biUnion id=(J.biUnion id).map f := by
  ext x
  constructor
  · intro hx
    obtain ⟨A,a,xa⟩ := mem_biUnion.mp hx
    obtain ⟨P,p,rfl⟩ := mem_familyMap.mp a
    obtain ⟨y,yp,rfl⟩ := mem_map.mp xa
    exact mem_map.mpr ⟨y,mem_biUnion.mpr ⟨P,p,yp⟩,rfl⟩
  · intro hx
    obtain ⟨y,h,rfl⟩ := mem_map.mp hx
    obtain ⟨P,p,yp⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨P.map f,mem_familyMap.mpr ⟨P,p,rfl⟩,mem_map.mpr ⟨y,yp,rfl⟩⟩

theorem familyMap_generated (f : V ↪ W) (M : Finset (Finset V)) :
    familyMap f (generatedFamily M)=generatedFamily (familyMap f M) := by
  classical
  ext A
  constructor
  · intro a
    obtain ⟨P,p,rfl⟩ := mem_familyMap.mp a
    obtain ⟨S,s,rfl⟩ := mem_generatedFamily.mp p
    have sub : familyMap f S⊆familyMap f M := by
      intro C c
      obtain ⟨Q,q,rfl⟩ := mem_familyMap.mp c
      exact mem_familyMap.mpr ⟨Q,s q,rfl⟩
    exact mem_generatedFamily.mpr ⟨familyMap f S,sub,familyMap_biUnion f S⟩
  · intro a
    obtain ⟨S,sh,rfl⟩ := mem_generatedFamily.mp a
    let K := M.filter (fun P => P.map f∈S)
    have same : familyMap f K=S := by
      ext B
      constructor
      · intro b
        obtain ⟨P,p,rfl⟩ := mem_familyMap.mp b
        exact (mem_filter.mp p).2
      · intro b
        obtain ⟨P,p,eq⟩ := mem_familyMap.mp (sh b)
        exact mem_familyMap.mpr ⟨P,mem_filter.mpr ⟨p,eq.symm ▸ b⟩,eq⟩
    refine mem_familyMap.mpr ⟨K.biUnion id,mem_generatedFamily.mpr ⟨K,filter_subset _ _,rfl⟩,?_⟩
    rw [←familyMap_biUnion,same]

private theorem block_score_mapped (f : V ↪ W) (K P : Finset V) :
    memberBlockScore (K.map f) (P.map f)=memberBlockScore K P := by
  rw [memberBlockScore_formula,memberBlockScore_formula,←map_inter,card_map,card_map,card_map]

private theorem imbalance_mapped (f : V ↪ W) (K P : Finset V) :
    gateImbalance (K.map f) (P.map f)=gateImbalance K P := by
  rw [gateImbalance,gateImbalance,←map_inter,card_map,card_map]

/-- A certified finite internal module can be embedded in an arbitrary
ambient type. No decision procedure runs on the ambient family. -/
theorem local_module_balance_relabel
    (f : V ↪ W) (M : Finset (Finset V)) (G K : Finset V)
    (loc : ∀ J : Finset (Finset V), (∀ P∈J,P⊆G) →
      (0≤∑ A∈disjointFamilyProduct J M,memberBlockScore K A) ∧
      (0≤∑ A∈disjointFamilyProduct J M,gateImbalance K A))
    (J : Finset (Finset W)) (sub : ∀ P∈J,P⊆G.map f) :
      (0≤∑ A∈disjointFamilyProduct J (familyMap f M),memberBlockScore (K.map f) A) ∧
      (0≤∑ A∈disjointFamilyProduct J (familyMap f M),gateImbalance (K.map f) A) := by
  classical
  let J' := G.powerset.filter (fun P => P.map f∈J)
  have eq : familyMap f J'=J := by
    ext A
    constructor
    · intro a
      obtain ⟨P,p,rfl⟩ := mem_familyMap.mp a
      exact (mem_filter.mp p).2
    · intro a
      obtain ⟨P,pg,pa⟩ := preimage_subset_of_map f G A (sub A a)
      exact mem_familyMap.mpr ⟨P,mem_filter.mpr ⟨mem_powerset.mpr pg,pa.symm ▸ a⟩,pa⟩
  obtain ⟨w,o⟩ := loc J' (fun P p => mem_powerset.mp (mem_filter.mp p).1)
  rw [←eq,←familyMap_union_product]
  unfold familyMap
  rw [sum_map,sum_map]
  constructor
  · simpa only [setMapEmbedding,Function.Embedding.coeFn_mk,block_score_mapped] using w
  · simpa only [setMapEmbedding,Function.Embedding.coeFn_mk,imbalance_mapped] using o

/-- Relabeling preserves union closure of the local input family. -/
theorem local_module_closed_balance_relabel
    (f : V ↪ W) (M : Finset (Finset V)) (G K : Finset V)
    (loc : ∀ J : Finset (Finset V), (∀ P∈J,P⊆G) →
      (∀ P∈J,∀ Q∈J,P∪Q∈J) →
      (0≤∑ A∈disjointFamilyProduct J M,memberBlockScore K A) ∧
      (0≤∑ A∈disjointFamilyProduct J M,gateImbalance K A))
    (J : Finset (Finset W)) (sub : ∀ P∈J,P⊆G.map f)
    (cl : ∀ P∈J,∀ Q∈J,P∪Q∈J) :
      (0≤∑ A∈disjointFamilyProduct J (familyMap f M),memberBlockScore (K.map f) A) ∧
      (0≤∑ A∈disjointFamilyProduct J (familyMap f M),gateImbalance (K.map f) A) := by
  classical
  let J' := G.powerset.filter (fun P => P.map f∈J)
  have eq : familyMap f J'=J := by
    ext A
    constructor
    · intro a
      obtain ⟨P,p,rfl⟩ := mem_familyMap.mp a
      exact (mem_filter.mp p).2
    · intro a
      obtain ⟨P,pg,pa⟩ := preimage_subset_of_map f G A (sub A a)
      exact mem_familyMap.mpr ⟨P,mem_filter.mpr ⟨mem_powerset.mpr pg,pa.symm ▸ a⟩,pa⟩
  have join : ∀ A∈J',∀ B∈J',A∪B∈J' := by
    intro A a B b
    obtain ⟨ap,am⟩ := mem_filter.mp a
    obtain ⟨bp,bm⟩ := mem_filter.mp b
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp ap) (mem_powerset.mp bp)),?_⟩
    rw [map_union]
    exact cl _ am _ bm
  obtain ⟨w,o⟩ := loc J' (fun P p => mem_powerset.mp (mem_filter.mp p).1) join
  rw [←eq,←familyMap_union_product]
  unfold familyMap
  rw [sum_map,sum_map]
  constructor
  · simpa only [setMapEmbedding,Function.Embedding.coeFn_mk,block_score_mapped] using w
  · simpa only [setMapEmbedding,Function.Embedding.coeFn_mk,imbalance_mapped] using o

#print axioms local_module_balance_relabel
#print axioms local_module_closed_balance_relabel
#print axioms familyMap_generated
end UnionClosedBoundary
