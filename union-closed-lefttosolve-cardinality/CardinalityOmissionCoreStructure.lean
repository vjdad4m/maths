import CardinalityMissingUnionWitness

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Points forced to be missing whenever x is missing. -/
def omissionClosure (F : Finset (Finset V)) (U : Finset V) (x : V) : Finset V :=
  U.filter fun y => ∀ A ∈ F, x ∉ A → y ∉ A

theorem omissionClosure_self (F : Finset (Finset V)) (U : Finset V) (x : V) (xu : x ∈ U) :
    x ∈ omissionClosure F U x := mem_filter.mpr ⟨xu,fun _ _ h => h⟩

theorem omissionClosure_trans (F : Finset (Finset V)) (U : Finset V) (x y : V)
    (hy : y ∈ omissionClosure F U x) :
    omissionClosure F U y ⊆ omissionClosure F U x := by
  intro z hz
  obtain ⟨zu,hz'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨zu,fun A aF ax => hz' A aF ((mem_filter.mp hy).2 A aF ax)⟩

def omissionCores (F : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  let Q := U.image (omissionClosure F U)
  Q.filter fun A => ∀ B ∈ Q, B ⊆ A → B = A

theorem omissionCore_exists_below (F : Finset (Finset V)) (U : Finset V) (x : V) (xu : x ∈ U) :
    ∃ C ∈ omissionCores F U, C ⊆ omissionClosure F U x := by
  classical
  let W := omissionClosure F U x
  have wn : W.Nonempty := ⟨x,omissionClosure_self F U x xu⟩
  obtain ⟨y,yW,hmin⟩ := W.exists_min_image (fun z => (omissionClosure F U z).card) wn
  let C := omissionClosure F U y
  have yU : y ∈ U := (mem_filter.mp yW).1
  have cd : C ⊆ W := omissionClosure_trans F U x y yW
  refine ⟨C,mem_filter.mpr ⟨mem_image_of_mem _ yU,?_⟩,cd⟩
  intro B bQ hB
  obtain ⟨z,zU,rfl⟩ := mem_image.mp bQ
  have zW : z ∈ W := cd (hB (omissionClosure_self F U z zU))
  exact eq_of_subset_of_card_le hB (hmin _ zW)

theorem omissionCore_characterization (F : Finset (Finset V)) (U C : Finset V)
    (hC : C ∈ omissionCores F U) :
    C.Nonempty ∧ C ⊆ U ∧ ∀ x ∈ C, omissionClosure F U x = C := by
  classical
  obtain ⟨hQ,min⟩ := mem_filter.mp hC
  obtain ⟨y,yu,ey⟩ := mem_image.mp hQ
  refine ⟨⟨y,ey ▸ omissionClosure_self F U y yu⟩,?_,?_⟩
  · rw [← ey]
    exact filter_subset _ _
  · intro x xc
    have xIn : x ∈ omissionClosure F U y := ey.symm ▸ xc
    have xu : x ∈ U := (mem_filter.mp xIn).1
    exact min (omissionClosure F U x) (mem_image_of_mem _ xu)
      (ey ▸ omissionClosure_trans F U y x xIn)

theorem omissionCores_disjoint (F : Finset (Finset V)) (U A B : Finset V)
    (hA : A ∈ omissionCores F U) (hB : B ∈ omissionCores F U) (h : A ≠ B) :
    Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro z za zb
  have e := (omissionCore_characterization F U A hA).2.2 z za
  have f := (omissionCore_characterization F U B hB).2.2 z zb
  exact h (e.symm.trans f)

theorem omissionCore_singleton_iff (F : Finset (Finset V)) (U : Finset V) (x : V)
    (xu : x ∈ U) (hₙ : (U.erase x).Nonempty)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ({x} : Finset V) ∈ omissionCores F U ↔ U.erase x ∈ F := by
  classical
  constructor
  · intro h
    by_contra n
    obtain ⟨y,yu,yx,imp⟩ := missing_coatom_has_prerequisite F U x hₙ hsub hu n
    have e := (omissionCore_characterization F U {x} h).2.2 x (mem_singleton_self _)
    have yy : y ∈ omissionClosure F U x := mem_filter.mpr ⟨yu,fun A aF ax ya => ax (imp _ aF ya)⟩
    exact yx (mem_singleton.mp (e ▸ yy))
  · intro h
    have xc : omissionClosure F U x = {x} := by
      ext y
      constructor
      · intro w
        have ny := (mem_filter.mp w).2 (U.erase x) h (notMem_erase _ _)
        have yu := (mem_filter.mp w).1
        by_contra na
        exact ny (mem_erase.mpr ⟨fun e => na (mem_singleton.mpr e),yu⟩)
      · rintro r
        rw [mem_singleton.mp r]
        exact omissionClosure_self F U x xu
    refine mem_filter.mpr ⟨xc ▸ mem_image_of_mem _ xu,?_⟩
    intro B bU bsub
    obtain ⟨y,yu,rfl⟩ := mem_image.mp bU
    have q := mem_singleton.mp (bsub (omissionClosure_self F U y yu))
    rwa [q]

/-- Any finite collection of membership implications admits an
omission partition into distinct cores and their assigned leaves.
If a family member omits a point in a region, it omits that region's core. -/
theorem omissionCore_regions (F : Finset (Finset V)) (U : Finset V) :
    ∃ R : Finset V → Finset V,
      (∀ C ∈ omissionCores F U, C ⊆ R C ∧ R C ⊆ U) ∧
      (∀ A ∈ omissionCores F U, ∀ B ∈ omissionCores F U, A ≠ B → Disjoint (R A) (R B)) ∧
      (∀ x ∈ U, ∃ C ∈ omissionCores F U, x ∈ R C) ∧
      (∀ C ∈ omissionCores F U, ∀ x ∈ R C, ∀ A ∈ F, x ∉ A → Disjoint C A) := by
  classical
  choose pick pk pkSub using fun x : U => omissionCore_exists_below F U x.val x.property
  let chosen (x : V) : Finset V := if u : x ∈ U then pick ⟨x,u⟩ else ∅
  let R (C : Finset V) := U.filter fun x => chosen x = C
  have chosenFits (x : V) (xu : x ∈ U) :
      chosen x ∈ omissionCores F U ∧ chosen x ⊆ omissionClosure F U x := by
    simp only [chosen,dif_pos xu]
    exact ⟨pk ⟨x,xu⟩,pkSub ⟨x,xu⟩⟩
  refine ⟨R,?_,?_,?_,?_⟩
  · intro C hC
    refine ⟨?_,filter_subset _ _⟩
    intro x xc
    obtain ⟨_,cu,eq⟩ := omissionCore_characterization F U C hC
    have xu := cu xc
    obtain ⟨o,sub⟩ := chosenFits x xu
    have eq' : chosen x = C := by
      have m := (mem_filter.mp hC).2
      exact m _ (mem_filter.mp o).1 (eq x xc ▸ sub)
    exact mem_filter.mpr ⟨xu,eq'⟩
  · intro A _ B _ ne
    apply Finset.disjoint_left.mpr
    intro x a b
    exact ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  · intro x xu
    exact ⟨chosen x,(chosenFits x xu).1,mem_filter.mpr ⟨xu,rfl⟩⟩
  · intro C _ x xR A aF xA
    obtain ⟨xu,eq⟩ := mem_filter.mp xR
    apply Finset.disjoint_left.mpr
    intro y yc
    have h := (chosenFits x xu).2 (eq.symm ▸ yc)
    exact (mem_filter.mp h).2 A aF xA

#print axioms omissionCore_singleton_iff
#print axioms omissionCore_regions
end UnionClosedBoundary
