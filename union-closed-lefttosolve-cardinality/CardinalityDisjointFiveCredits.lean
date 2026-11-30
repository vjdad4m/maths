import CardinalitySmall
import Mathlib.Data.Finset.Card

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem recover_inside_of_disjoint {A B C : Finset V} (sub : A⊆B) (d : Disjoint B C) :
    (A∪C)∩B=A := by
  ext x
  constructor
  · intro h
    obtain ⟨h,xb⟩ := mem_inter.mp h
    rcases mem_union.mp h with a|c
    · exact a
    · exact False.elim (disjoint_left.mp d xb c)
  · intro a
    exact mem_inter.mpr ⟨mem_union_left _ a,sub a⟩

/-- Every rank-r member inside either of two disjoint quintics creates a
distinct rank-(r+5) member by adjoining the other quintic, if r<5. -/
theorem disjoint_five_inside_credit
    (F : Finset (Finset V)) (B C : Finset V) (bF : B∈F) (cF : C∈F)
    (b5 : B.card=5) (c5 : C.card=5) (d : Disjoint B C)
    (hu : ∀ A∈F, ∀ D∈F, A∪D∈F)
    (r : ℕ) (small : r<5) :
    (F.filter (fun A => A.card=r ∧ (A⊆B ∨ A⊆C))).card ≤
      (F.filter (fun A => A.card=r+5)).card := by
  classical
  let I := F.filter fun A => A.card=r ∧ (A⊆B ∨ A⊆C)
  let g (A : Finset V) := A∪(if A⊆B then C else B)
  have found (A : Finset V) (aI : A∈I) : g A ∈ F ∧ (g A).card=r+5 := by
    obtain ⟨aF,ar,side⟩ := mem_filter.mp aI
    by_cases e : A⊆B
    · dsimp [g]
      rw [if_pos e]
      exact ⟨hu _ aF _ cF,by rw [card_union_of_disjoint (d.mono_left e),ar,c5]⟩
    · have s := side.resolve_left e
      dsimp [g]
      rw [if_neg e]
      exact ⟨hu _ aF _ bF,by rw [card_union_of_disjoint (d.symm.mono_left s),ar,b5]⟩
  have inj : Set.InjOn g (↑I : Set (Finset V)) := by
    intro A aI D dI eq
    by_cases aB : A⊆B <;> by_cases dB : D⊆B
    · have h : A∪C=D∪C := by simpa [g,aB,dB] using eq
      have t := congrArg (fun X : Finset V => X∩B) h
      simpa only [recover_inside_of_disjoint aB d,recover_inside_of_disjoint dB d] using t
    · have hD : B⊆g D := by simp [g,dB,subset_union_right]
      have hA : C⊆g A := by simp [g,aB,subset_union_right]
      have h := card_le_card (union_subset (eq.symm ▸ hD : B⊆g A) hA)
      rw [card_union_of_disjoint d,b5,c5,(found _ aI).2] at h
      omega
    · have hA : B⊆g A := by simp [g,aB,subset_union_right]
      have hD : C⊆g D := by simp [g,dB,subset_union_right]
      have h := card_le_card (union_subset hA (eq.symm ▸ hD : C⊆g A))
      rw [card_union_of_disjoint d,b5,c5,(found _ aI).2] at h
      omega
    · have aC := (mem_filter.mp (show A∈I from aI)).2.2.resolve_left aB
      have dC := (mem_filter.mp (show D∈I from dI)).2.2.resolve_left dB
      have h : A∪B=D∪B := by simpa [g,aB,dB] using eq
      have t := congrArg (fun X : Finset V => X∩C) h
      simpa only [recover_inside_of_disjoint aC d.symm,recover_inside_of_disjoint dC d.symm] using t
  have inc : I.image g⊆F.filter (fun A => A.card=r+5) := by
    intro A h
    obtain ⟨X,xI,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr (found X xI)
  have u := card_le_card inc
  rwa [card_image_of_injOn inj] at u

#print axioms disjoint_five_inside_credit
end UnionClosedBoundary
