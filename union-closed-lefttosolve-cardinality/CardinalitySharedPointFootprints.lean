import CardinalityDisjointFamilyProduct
import Mathlib.Data.Finset.SDiff

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def bareFootprints (F : Finset (Finset V)) (s : V) : Finset (Finset V) :=
  F.filter (fun A => s∉A)

def raisedFootprints (F : Finset (Finset V)) (s : V) : Finset (Finset V) :=
  (F.filter (fun A => s∈A)).image (fun A => A.erase s)

def forcedAbsentFootprints (F : Finset (Finset V)) (s : V) : Finset (Finset V) :=
  bareFootprints F s \ raisedFootprints F s

def forcedPresentFootprints (F : Finset (Finset V)) (s : V) : Finset (Finset V) :=
  raisedFootprints F s \ bareFootprints F s

theorem mem_bareFootprints {F : Finset (Finset V)} {s : V} {R : Finset V} :
    R∈bareFootprints F s ↔ R∈F ∧ s∉R := mem_filter

theorem mem_raisedFootprints {F : Finset (Finset V)} {s : V} {R : Finset V} :
    R∈raisedFootprints F s ↔ insert s R∈F ∧ s∉R := by
  constructor
  · intro h
    obtain ⟨A,a,eq⟩ := mem_image.mp h
    obtain ⟨aF,sa⟩ := mem_filter.mp a
    have absent : s∉A.erase s := notMem_erase _ _
    rw [←eq,insert_erase sa]
    exact ⟨aF,absent⟩
  · rintro ⟨a,absent⟩
    refine mem_image.mpr ⟨insert s R,mem_filter.mpr ⟨a,mem_insert_self ..⟩,?_⟩
    exact erase_insert absent

def footprintBalance (F : Finset (Finset V)) (s : V) (w : Finset V→ℤ) : ℤ :=
  ∑ A∈F,if s∈A then w (A.erase s) else -w A

/-- The optional footprints cancel exactly for any assigned footprint
cost. Only forced-present and forced-absent footprints remain. -/
theorem footprintBalance_by_forced
    (F : Finset (Finset V)) (s : V) (w : Finset V→ℤ) :
    footprintBalance F s w =
      (∑ R∈forcedPresentFootprints F s,w R) -
      (∑ R∈forcedAbsentFootprints F s,w R) := by
  classical
  let L := F.filter (fun A => s∈A)
  let Bare := bareFootprints F s
  let Raised := raisedFootprints F s
  let K := Raised∩Bare
  have regroup :
      footprintBalance F s w =
        (∑ A∈L,w (A.erase s))-(∑ A∈Bare,w A) := by
    unfold footprintBalance
    rw [←sum_filter_add_sum_filter_not F (fun A => s∈A)]
    change (∑ A∈L,_) + (∑ A∈Bare,_) = _
    have first : (∑ A∈L,if s∈A then w (A.erase s) else -w A) =
        ∑ A∈L,w (A.erase s) := by
      apply sum_congr rfl
      intro A h
      rw [if_pos (mem_filter.mp h).2]
    have second : (∑ A∈Bare,if s∈A then w (A.erase s) else -w A) =
        ∑ A∈Bare,-w A := by
      apply sum_congr rfl
      intro A h
      rw [if_neg (mem_bareFootprints.mp h).2]
    rw [first,second,sum_neg_distrib,sub_eq_add_neg]
  have inj : Set.InjOn (fun A : Finset V => A.erase s) (↑L : Set (Finset V)) := by
    intro A a B b eq
    have sa := (mem_filter.mp a).2
    have sb := (mem_filter.mp b).2
    change A.erase s=B.erase s at eq
    rw [←insert_erase sa,←insert_erase sb,eq]
  have convert : (∑ A∈L,w (A.erase s))=∑ A∈Raised,w A := (sum_image inj).symm
  rw [regroup,convert]
  have r : (∑ A∈Raised\Bare,w A)+∑ A∈K,w A=∑ A∈Raised,w A := by
    rw [←sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  have l : (∑ A∈Bare\Raised,w A)+∑ A∈K,w A=∑ A∈Bare,w A := by
    change (∑ A∈Bare\Raised,w A)+∑ A∈Raised∩Bare,w A=_
    rw [inter_comm Raised Bare,←sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  change (∑ A∈Raised,w A)-(∑ A∈Bare,w A) =
    (∑ A∈Raised\Bare,w A)-(∑ A∈Bare\Raised,w A)
  omega

theorem score_eq_weighted_footprint_balance (F : Finset (Finset V)) (s : V) :
    score F s=footprintBalance F s (fun R => (R.card:ℤ)+1) := by
  unfold score footprintBalance
  apply sum_congr rfl
  intro A _
  by_cases h : s∈A
  · simp [contribution,h,card_erase_of_mem h]
    have pos := card_pos.mpr (show A.Nonempty from ⟨s,h⟩)
    omega
  · simp [contribution,h]
    omega

theorem ordinary_eq_unweighted_footprint_balance (F : Finset (Finset V)) (s : V) :
    (∑ A∈F,if s∈A then (1:ℤ) else -1)=footprintBalance F s (fun _ => 1) := rfl

#print axioms footprintBalance_by_forced
#print axioms score_eq_weighted_footprint_balance
end UnionClosedBoundary
