import CardinalityTiedRankLayers
import CardinalityTiedCommonTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A collection of indivisible nonempty blocks with one distinct
representative per block. Block sizes may differ arbitrarily. -/
structure TiedExpansion (V : Type*) [DecidableEq V] where
  index : Finset V
  block : V→Finset V
  rep : ∀ x∈index,x∈block x
  separated : (↑index : Set V).PairwiseDisjoint block

namespace TiedExpansion

def expand (D : TiedExpansion V) (A : Finset V) : Finset V := A.biUnion D.block

def family (D : TiedExpansion V) (H : Finset (Finset V)) : Finset (Finset V) :=
  (generatedFamily H).image D.expand

theorem expand_union (D : TiedExpansion V) (A C : Finset V) :
    D.expand (A∪C)=D.expand A∪D.expand C := by
  classical
  ext x
  simp only [expand,mem_biUnion,mem_union]
  constructor
  · rintro ⟨y,yA|yC,xy⟩
    · exact Or.inl ⟨y,yA,xy⟩
    · exact Or.inr ⟨y,yC,xy⟩
  · rintro (⟨y,yA,xy⟩|⟨y,yC,xy⟩)
    · exact ⟨y,Or.inl yA,xy⟩
    · exact ⟨y,Or.inr yC,xy⟩

theorem rep_mem_expand_iff (D : TiedExpansion V) (A : Finset V) (sub : A⊆D.index)
    (x : V) (xD : x∈D.index) : x∈D.expand A ↔ x∈A := by
  classical
  constructor
  · intro xA
    obtain ⟨y,ya,xy⟩ := mem_biUnion.mp xA
    have same : x=y := by
      by_contra n
      exact disjoint_left.mp (D.separated xD (sub ya) n) (D.rep x xD) xy
    exact same.symm ▸ ya
  · intro xa
    exact mem_biUnion.mpr ⟨x,xa,D.rep x xD⟩

theorem expansion_tied (D : TiedExpansion V) (A : Finset V) (sub : A⊆D.index)
    (x : V) (xD : x∈D.index) :
    (x∈D.expand A→D.block x⊆D.expand A) ∧ (x∉D.expand A→Disjoint (D.expand A) (D.block x)) := by
  classical
  constructor
  · intro xa z b
    exact mem_biUnion.mpr ⟨x,(D.rep_mem_expand_iff A sub x xD).mp xa,b⟩
  · intro nx
    apply disjoint_left.mpr
    intro z zA zx
    obtain ⟨y,yA,zy⟩ := mem_biUnion.mp zA
    have ne : y≠x := fun e => nx ((D.rep_mem_expand_iff A sub x xD).mpr (e ▸ yA))
    exact disjoint_left.mp (D.separated (sub yA) xD ne) zy zx

theorem family_closed (D : TiedExpansion V) (H : Finset (Finset V)) :
    ∀ A∈D.family H,∀ C∈D.family H,A∪C∈D.family H := by
  intro A a C c
  obtain ⟨P,p,rfl⟩ := mem_image.mp a
  obtain ⟨Q,q,rfl⟩ := mem_image.mp c
  exact mem_image.mpr ⟨P∪Q,generatedFamily_closed H P p Q q,D.expand_union P Q⟩

theorem family_generator (D : TiedExpansion V) (H : Finset (Finset V)) (A : Finset V)
    (a : A∈H) : D.expand A∈D.family H :=
  mem_image_of_mem _ (generatedFamily_contains a)

theorem family_tied (D : TiedExpansion V) (H : Finset (Finset V)) (sub : H.biUnion id⊆D.index)
    (A : Finset V) (a : A∈D.family H) (x : V) (xD : x∈D.index) :
    (x∈A→D.block x⊆A) ∧ (x∉A→Disjoint A (D.block x)) := by
  obtain ⟨P,p,rfl⟩ := mem_image.mp a
  exact D.expansion_tied P ((generatedFamily_support p).trans sub) x xD

theorem expand_biUnion (D : TiedExpansion V) (S : Finset (Finset V)) :
    D.expand (S.biUnion id)=(S.image D.expand).biUnion id := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨i,iq,xi⟩ := mem_biUnion.mp h
    obtain ⟨A,a,iA⟩ := mem_biUnion.mp iq
    exact mem_biUnion.mpr ⟨D.expand A,mem_image_of_mem _ a,mem_biUnion.mpr ⟨i,iA,xi⟩⟩
  · intro h
    obtain ⟨A,a,xA⟩ := mem_biUnion.mp h
    obtain ⟨P,p,rfl⟩ := mem_image.mp a
    obtain ⟨i,ip,xi⟩ := mem_biUnion.mp xA
    exact mem_biUnion.mpr ⟨i,mem_biUnion.mpr ⟨P,p,ip⟩,xi⟩

theorem family_eq_generated_images (D : TiedExpansion V) (H : Finset (Finset V)) :
    D.family H=generatedFamily (H.image D.expand) := by
  classical
  ext A
  constructor
  · intro a
    obtain ⟨P,p,rfl⟩ := mem_image.mp a
    obtain ⟨S,s,rfl⟩ := mem_generatedFamily.mp p
    exact mem_generatedFamily.mpr ⟨S.image D.expand,image_subset_image s,(D.expand_biUnion S).symm⟩
  · intro a
    obtain ⟨S,s,rfl⟩ := mem_generatedFamily.mp a
    let K := H.filter (fun P => D.expand P∈S)
    have eq : K.image D.expand=S := by
      ext B
      constructor
      · intro h
        obtain ⟨P,p,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp p).2
      · intro h
        obtain ⟨P,p,e⟩ := mem_image.mp (s h)
        exact mem_image.mpr ⟨P,mem_filter.mpr ⟨p,e.symm ▸ h⟩,e⟩
    refine mem_image.mpr ⟨K.biUnion id,mem_generatedFamily.mpr ⟨K,filter_subset _ _,rfl⟩,?_⟩
    rw [D.expand_biUnion,eq]

end TiedExpansion

private def moduleProjection {n : ℕ} (e : Fin n↪V) (A : Finset V) : Finset (Fin n) :=
  univ.filter (fun i => e i∈A)

private theorem moduleProjection_union {n : ℕ} (e : Fin n↪V) (A C : Finset V) :
    moduleProjection e (A∪C)=moduleProjection e A∪moduleProjection e C := by
  ext i
  simp [moduleProjection]

private theorem moduleProjection_map {n : ℕ} (e : Fin n↪V) (A : Finset (Fin n)) :
    moduleProjection e (A.map e)=A := by
  ext i
  simp [moduleProjection]

/-- Transfer a local result that assumes a finite board of states
from a private module in the representative generating family to
its arbitrary tied-block expansion. -/
theorem generated_tied_private_module_on_board {n : ℕ}
    (D : TiedExpansion V) (e : Fin n↪V) (E : Finset (Finset V))
    (M : Finset (Finset (Fin n))) (G : Finset (Fin n)) (u : Fin n→ℕ)
    (i₀ : Fin n) (pos : 0<u i₀)
    (eD : ∀ i,e i∈D.index)
    (sub : (E∪familyMap e M).biUnion id⊆D.index)
    (outside : ∀ A∈E,A∩((univ:Finset (Fin n)).map e)⊆G.map e)
    (law : ∀ J : Finset (Finset (Fin n)),
      J⊆disjointFamilyProduct G.powerset (generatedFamily M) →
      (∀ A∈J,∀ C∈M,A∪C∈J) →
      (0≤∑ A∈J,maskWeightedIntrinsic u A) ∧ (0≤∑ A∈J,maskWeightedOrdinary u A)) :
    ∃ x∈((univ:Finset (Fin n)).map e),0≤score (D.family (E∪familyMap e M)) x := by
  classical
  let H := E∪familyMap e M
  have forced (I : Finset (Fin n)) (i : I∈M) :
      I.biUnion (fun j => D.block (e j))∈D.family H := by
    rw [←biUnion_map_block]
    exact D.family_generator H (I.map e) (mem_union_right _ (mem_familyMap.mpr ⟨I,i,rfl⟩))
  have d : (Set.univ : Set (Fin n)).PairwiseDisjoint (fun i => D.block (e i)) :=
    fun i _ j _ ne => D.separated (eD i) (eD j) (fun h => ne (e.injective h))
  have projOut (A : Finset V) (a : A∈generatedFamily E) : moduleProjection e A⊆G := by
    intro i ith
    obtain ⟨S,s,rfl⟩ := mem_generatedFamily.mp a
    have p : e i∈S.biUnion id := (mem_filter.mp ith).2
    obtain ⟨B,bb,ib⟩ := mem_biUnion.mp p
    have r := outside B (s bb) (mem_inter.mpr ⟨ib,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    obtain ⟨j,jg,eq⟩ := mem_map.mp r
    exact e.injective eq ▸ jg
  have board (A : Finset V) (a : A∈D.family H) :
      moduleProjection e A∈disjointFamilyProduct G.powerset (generatedFamily M) := by
    obtain ⟨Q,q,rfl⟩ := mem_image.mp a
    have repEq : moduleProjection e (D.expand Q)=moduleProjection e Q := by
      ext i
      simpa only [moduleProjection,mem_filter,mem_univ,true_and] using
        D.rep_mem_expand_iff Q ((generatedFamily_support q).trans sub) (e i) (eD i)
    rw [repEq]
    change Q∈generatedFamily (E∪familyMap e M) at q
    rw [generatedFamily_union_of_generators] at q
    obtain ⟨P,p,R,r,rfl⟩ := mem_familyUnionProduct.mp q
    rw [←familyMap_generated] at r
    obtain ⟨S,s,rfl⟩ := mem_familyMap.mp r
    refine mem_familyUnionProduct.mpr ⟨moduleProjection e P,mem_powerset.mpr (projOut P p),S,s,?_⟩
    rw [moduleProjection_union,moduleProjection_map]
  obtain ⟨i,ok⟩ := weighted_witness_from_forced_tied_blocks_of_board (D.family H)
    (fun i => D.block (e i)) e (fun i => D.rep _ (eD i)) d M
    (disjointFamilyProduct G.powerset (generatedFamily M)) u i₀ pos (D.family_closed H)
    (fun A a i => D.family_tied H sub A a (e i) (eD i)) forced board
    (fun J j _ o => law J j o)
  exact ⟨e i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,ok⟩

#print axioms TiedExpansion.family_tied
#print axioms generated_tied_private_module_on_board
end UnionClosedBoundary
