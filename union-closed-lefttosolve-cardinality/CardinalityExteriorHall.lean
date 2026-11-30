import CardinalityExteriorPromotion
import Mathlib.Combinatorics.Hall.Finite

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Possible larger exteriors containing the proposed witness, with all
of the source exterior's traces still available. -/
def exteriorPromotionNeighbors
    (F : Finset (Finset V)) (T : Finset V) (y : V) (R : Finset V) : Finset (Finset V) :=
  (F.image (fun A => A\T)).filter fun S =>
    R⊆S ∧ y∈S ∧ pointTraceFamily F T R⊆pointTraceFamily F T S

/-- Hall's finite matching criterion gives a global weighted witness
without requiring a single exterior member to be added everywhere. -/
theorem cardinalityWeighted_exterior_hall
    (F : Finset (Finset V)) (T : Finset V) (y : V) (yT : y∉T)
    (hall : ∀ C : Finset (Finset V),
      C⊆(F.image (fun A => A\T)).filter (fun R => y∉R) →
      C.card≤(C.biUnion (exteriorPromotionNeighbors F T y)).card) :
    0≤score F y := by
  classical
  let D := (F.image (fun A => A\T)).filter (fun R => y∉R)
  let L := {R : Finset V // R∈D}
  let neighbors (R : L) := exteriorPromotionNeighbors F T y R.val
  have hd : ∀ a : Finset L, a.card≤(a.biUnion neighbors).card := by
    intro a
    let C := a.image Subtype.val
    have room : C⊆D := by
      intro R r
      obtain ⟨w,_,rfl⟩ := mem_image.mp r
      exact w.property
    have card : C.card=a.card := card_image_of_injective a Subtype.val_injective
    have eq : C.biUnion (exteriorPromotionNeighbors F T y)=a.biUnion neighbors := by
      ext S
      simp only [mem_biUnion]
      constructor
      · rintro ⟨R,Rc,r⟩
        obtain ⟨v,vv,rfl⟩ := mem_image.mp Rc
        exact ⟨v,vv,r⟩
      · rintro ⟨v,vv,r⟩
        exact ⟨v.val,mem_image.mpr ⟨v,vv,rfl⟩,r⟩
    have h := hall C room
    rwa [card,eq] at h
  obtain ⟨choose,one,prop⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hd
  let select (R : Finset V) := if h : R∈D then choose ⟨R,h⟩ else ∅
  have bySelect (R : Finset V) (h : R∈D) : select R=choose ⟨R,h⟩ := by
    simp [select,h]
  apply score_nonnegative_of_exterior_promotion F T y yT select
  · intro R r yr
    have hr : R∈D := mem_filter.mpr ⟨r,yr⟩
    have hx := prop ⟨R,hr⟩
    change choose ⟨R,hr⟩∈exteriorPromotionNeighbors F T y R at hx
    obtain ⟨inside,grow,hy,nest⟩ := mem_filter.mp hx
    rw [bySelect R hr]
    refine ⟨grow,hy,?_,nest⟩
    obtain ⟨A,_,eq⟩ := mem_image.mp inside
    rw [←eq]
    exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  · intro R r S s yr ys eq
    have ar : R∈D := mem_filter.mpr ⟨r,yr⟩
    have as : S∈D := mem_filter.mpr ⟨s,ys⟩
    rw [bySelect R ar,bySelect S as] at eq
    exact congrArg Subtype.val (one eq)

#print axioms cardinalityWeighted_exterior_hall
end UnionClosedBoundary
