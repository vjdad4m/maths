import CardinalityInjectiveAugmentation
import Mathlib.Order.Atoms

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A finite upper semimodular lattice represented by sets with union
as join has a weighted witness. For an atom, joining onto an
x-avoiding member is a cover, so the extension is injective. -/
theorem cardinalityWeighted_upper_semimodular_image
    {L : Type*} [Fintype L] [Lattice L] [OrderBot L] [IsUpperModularLattice L]
    (e : L ↪o Finset V) (join : ∀ A B : L,e (A⊔B)=e A∪e B)
    (B : L) (atom : IsAtom B) :
    ∃ x∈e B,0≤score ((univ : Finset L).image e) x := by
  classical
  let F := (univ : Finset L).image e
  have ev {A C : L} : (e A⊆e C) ↔ A≤C := e.le_iff_le
  have proper : e (⊥:L) ⊂ e B := by
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨ev.mpr bot_le,fun h => atom.1 (e.injective h.symm)⟩
  obtain ⟨x,xb,_⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card proper)
  refine ⟨x,xb,score_nonnegative_of_covering_anchor F (e B) (mem_image_of_mem _ (mem_univ _)) x xb ?_ ?_⟩
  · intro A a C c
    obtain ⟨a,_,rfl⟩ := mem_image.mp a
    obtain ⟨c,_,rfl⟩ := mem_image.mp c
    rw [←join]
    exact mem_image_of_mem _ (mem_univ _)
  · intro A ha avoid C hc low hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨c,_,rfl⟩ := mem_image.mp hc
    have nab : ¬B≤a := fun bb => avoid (ev.mpr bb xb)
    have mlt : a⊓B<B := lt_of_le_of_ne inf_le_right (fun eq => nab (eq ▸ inf_le_left))
    have me : a⊓B=⊥ := atom.2 _ mlt
    have ab : a⊓B ⋖ B := by
      refine ⟨mlt,?_⟩
      intro d lowD highD
      exact (ne_of_lt lowD) (me.trans (atom.2 _ highD).symm)
    have cover : a ⋖ a⊔B := ab.sup_of_inf_right
    have hi' : c<a⊔B := by
      rw [←join] at hi
      obtain ⟨h,e'⟩ := Finset.ssubset_iff_subset_ne.mp hi
      exact lt_of_le_of_ne (ev.mp h) (fun z => e' (congrArg e z))
    have same : a=c := by
      by_contra neq
      exact cover.2 (lt_of_le_of_ne (ev.mp low) neq) hi'
    exact congrArg e same.symm

#print axioms cardinalityWeighted_upper_semimodular_image
end UnionClosedBoundary
