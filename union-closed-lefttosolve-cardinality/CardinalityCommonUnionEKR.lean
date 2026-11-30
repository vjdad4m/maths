import CardinalityFiniteMask
import Mathlib.Combinatorics.SetFamily.KruskalKatona

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If a set T is absent from a union-closed family, the
equal-sized complements in T of its contained members intersect
pairwise. Hence the Erdős–Ko–Rado bound limits the number of such
members of each sufficiently large rank. -/
theorem common_union_ekr_bound
    (F : Finset (Finset V)) (T : Finset V)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (absent : T∉F)
    (r : ℕ) (small : r≤T.card/2) :
    (F.filter (fun A => A⊆T ∧ (T\A).card=r)).card≤(T.card-1).choose (r-1) := by
  classical
  let Q := F.filter (fun A => A⊆T ∧ (T\A).card=r)
  let e0 : Fin T.card ≃ {x : V // x∈T} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let e : Fin T.card ↪ V := e0.toEmbedding.trans (Function.Embedding.subtype (·∈T))
  let enc (A : Finset V) := (univ : Finset (Fin T.card)).filter (fun i => e i∈T\A)
  let H := Q.image enc
  have into (x : V) (xT : x∈T) : ∃ j, e j=x := by
    obtain ⟨i,hi⟩ := e0.surjective ⟨x,xT⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have enc_img (A : Finset V) : (enc A).map e=T\A := by
    ext x
    constructor
    · intro xm
      obtain ⟨i,im,rfl⟩ := mem_map.mp xm
      exact (mem_filter.mp im).2
    · intro xm
      obtain ⟨i,rfl⟩ := into x (mem_sdiff.mp xm).1
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,xm⟩,rfl⟩
  have eqCard (A : Finset V) : (enc A).card=(T\A).card := by
    rw [←enc_img,card_map]
  have inj : Set.InjOn enc Q := by
    intro A a B b eq
    have comp : T\A=T\B := by rw [←enc_img,eq,enc_img]
    have sa := (mem_filter.mp a).2.1
    have sb := (mem_filter.mp b).2.1
    ext x
    constructor
    · intro xA
      by_contra! xB
      have tB : x∈T\B := mem_sdiff.mpr ⟨sa xA,xB⟩
      exact (mem_sdiff.mp (comp.symm ▸ tB)).2 xA
    · intro xB
      by_contra! xA
      have tA : x∈T\A := mem_sdiff.mpr ⟨sb xB,xA⟩
      exact (mem_sdiff.mp (comp ▸ tA)).2 xB
  have sized : (H : Set (Finset (Fin T.card))).Sized r := by
    intro I im
    obtain ⟨A,am,rfl⟩ := mem_image.mp im
    exact (eqCard A).trans (mem_filter.mp am).2.2
  have intersects : (H : Set (Finset (Fin T.card))).Intersecting := by
    intro I im J jm disj
    obtain ⟨A,am,rfl⟩ := mem_image.mp im
    obtain ⟨B,bm,rfl⟩ := mem_image.mp jm
    obtain ⟨aF,aT,_⟩ := mem_filter.mp am
    obtain ⟨bF,bT,_⟩ := mem_filter.mp bm
    have hUnion : A∪B=T := by
      apply subset_antisymm (union_subset aT bT)
      intro x xT
      by_contra! out
      obtain ⟨i,eq⟩ := into x xT
      have na : x∉A := fun h => out (mem_union_left B h)
      have nb : x∉B := fun h => out (mem_union_right A h)
      exact (Finset.disjoint_left.mp disj)
        (mem_filter.mpr ⟨mem_univ _,eq.symm ▸ mem_sdiff.mpr ⟨xT,na⟩⟩)
        (mem_filter.mpr ⟨mem_univ _,eq.symm ▸ mem_sdiff.mpr ⟨xT,nb⟩⟩)
    exact absent (hUnion ▸ hu _ aF _ bF)
  have proof := erdos_ko_rado intersects sized small
  rwa [show H=Q.image enc from rfl,card_image_of_injOn inj] at proof

#print axioms common_union_ekr_bound
end UnionClosedBoundary
