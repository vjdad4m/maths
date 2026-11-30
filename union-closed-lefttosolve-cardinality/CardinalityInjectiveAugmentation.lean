import CardinalityGeneratedFamilies
import Mathlib.Order.ModularLattice

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Any injective strict augmentation from members missing x to
members hitting x pays the cardinality-weighted balance directly. -/
theorem score_nonnegative_of_strict_extension
    (F : Finset (Finset V)) (x : V) (g : Finset V→Finset V)
    (maps : ∀ A∈F,x∉A → g A∈F ∧ x∈g A ∧ A⊆g A)
    (inj : Set.InjOn g (↑(F.filter (fun A => x∉A)) : Set (Finset V))) :
    0≤score F x := by
  classical
  let N := F.filter (fun A => x∉A)
  let Y := F.filter (fun A => x∈A)
  have reserve : N.image g⊆Y := by
    intro B b
    obtain ⟨A,a,rfl⟩ := mem_image.mp b
    obtain ⟨f,m,_⟩ := maps A (mem_filter.mp a).1 (mem_filter.mp a).2
    exact mem_filter.mpr ⟨f,m⟩
  have growth (A : Finset V) (a : A∈N) : A.card+1≤(g A).card := by
    obtain ⟨_,xg,sub⟩ := maps A (mem_filter.mp a).1 (mem_filter.mp a).2
    have proper : A⊂g A :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => (mem_filter.mp a).2 (e.symm ▸ xg)⟩
    exact Nat.succ_le_of_lt (card_lt_card proper)
  apply (score_nonneg_iff F x).2
  change (∑ A∈N,(A.card+1))≤∑ A∈Y,A.card
  calc
    _ ≤ ∑ A∈N,(g A).card := sum_le_sum growth
    _ = ∑ B∈N.image g,B.card := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg reserve (fun _ _ _ => Nat.zero_le _)

/-- Union with one anchor is sufficient when its join covers every
member that misses the chosen point. -/
theorem score_nonnegative_of_covering_anchor
    (F : Finset (Finset V)) (B : Finset V) (b : B∈F) (x : V) (xb : x∈B)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (step : ∀ A∈F,x∉A→∀ C∈F,A⊆C→ C⊂A∪B→ C=A) :
    0≤score F x := by
  apply score_nonnegative_of_strict_extension F x (fun A => A∪B)
    (fun A a _ => ⟨cl A a B b,mem_union_right _ xb,subset_union_left⟩)
  intro A a C c e
  change A∪B=C∪B at e
  obtain ⟨aF,na⟩ := mem_filter.mp a
  obtain ⟨cF,nc⟩ := mem_filter.mp c
  have joint : A∪C⊂A∪B := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨union_subset subset_union_left ?_,?_⟩
    · exact e.symm ▸ subset_union_left
    · intro eq
      exact (mem_union.mp (eq.symm ▸ mem_union_right _ xb)).elim na nc
  have ja := step A aF na (A∪C) (cl A aF C cF) subset_union_left joint
  have jc := step C cF nc (A∪C) (cl A aF C cF) subset_union_right (e ▸ joint)
  exact ja.symm.trans jc

/-- Recover an absent-point input after appending the anchor. Each
generator that meets the anchor without using x has an exterior
signal not supplied by any other x-avoiding generator. -/
theorem generated_score_of_exterior_signals
    (H : Finset (Finset V)) (B : Finset V) (b : B∈H) (x : V) (xb : x∈B)
    (signals : ∀ C∈H,x∉C→(C∩B).Nonempty→
      ∃ z∈C,z∉B ∧ ∀ D∈H,z∈D→D=C ∨ x∈D) :
    0≤score (generatedFamily H) x := by
  apply score_nonnegative_of_strict_extension (generatedFamily H) x (fun A => A∪B)
    (fun A a _ => ⟨generatedFamily_closed H A a B (generatedFamily_contains b),
      mem_union_right _ xb,subset_union_left⟩)
  intro A a P p e
  obtain ⟨aF,na⟩ := mem_filter.mp a
  obtain ⟨pF,np⟩ := mem_filter.mp p
  have outside (z : V) (n : z∉B) : z∈A↔z∈P := by
    change A∪B=P∪B at e
    have eq := congrArg (fun T : Finset V => z∈T) e
    simpa only [mem_union,n,or_false] using (iff_of_eq eq)
  have recover (C : Finset V) (c : C∈H) (nc : x∉C)
      (touch : (C∩B).Nonempty) : C⊆A ↔ C⊆P := by
    obtain ⟨z,zc,nz,source⟩ := signals C c nc touch
    have signal (Q : Finset V) (q : Q∈generatedFamily H) (nq : x∉Q) :
        z∈Q→C⊆Q := by
      intro zq
      obtain ⟨S,sub,rfl⟩ := mem_generatedFamily.mp q
      obtain ⟨D,d,zd⟩ := mem_biUnion.mp zq
      rcases source D (sub d) zd with rfl|xd
      · exact fun w wc => mem_biUnion.mpr ⟨D,d,wc⟩
      · exact False.elim (nq (mem_biUnion.mpr ⟨D,d,xd⟩))
    exact ⟨fun s => signal P pF np ((outside z nz).mp (s zc)),
      fun s => signal A aF na ((outside z nz).mpr (s zc))⟩
  ext y
  by_cases yb : y∈B
  · have tr (Q : Finset V) (q : Q∈generatedFamily H) (nq : x∉Q) :
        y∈Q→∃ C∈H,x∉C ∧ y∈C ∧ C⊆Q := by
      intro yq
      obtain ⟨S,sub,rfl⟩ := mem_generatedFamily.mp q
      obtain ⟨C,c,yc⟩ := mem_biUnion.mp yq
      have s : C⊆S.biUnion id := fun z zc => mem_biUnion.mpr ⟨C,c,zc⟩
      exact ⟨C,sub c,fun xn => nq (s xn),yc,s⟩
    constructor
    · intro ya
      obtain ⟨C,c,nc,yc,sub⟩ := tr A aF na ya
      exact (recover C c nc ⟨y,mem_inter.mpr ⟨yc,yb⟩⟩).mp sub yc
    · intro yp
      obtain ⟨C,c,nc,yc,sub⟩ := tr P pF np yp
      exact (recover C c nc ⟨y,mem_inter.mpr ⟨yc,yb⟩⟩).mpr sub yc
  · exact outside y yb

#print axioms score_nonnegative_of_strict_extension
#print axioms score_nonnegative_of_covering_anchor
#print axioms generated_score_of_exterior_signals
end UnionClosedBoundary
