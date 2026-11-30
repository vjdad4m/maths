import CardinalityNineIntervalPacking
import CardinalityNineSexticPairGeometry

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- Omitted pairs of the seven-sets on a nine-point ground set. -/
def nineSevenOmissions (F : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  (U.powersetCard 2).filter fun A => U \ A ∈ F

theorem mem_nineSevenOmissions (F : Finset (Finset V)) (U A : Finset V) :
    A ∈ nineSevenOmissions F U ↔ A ⊆ U ∧ A.card = 2 ∧ U \ A ∈ F := by
  simp [nineSevenOmissions,and_assoc]

theorem nineSevenOmissions_card (F : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U) :
    (nineSevenOmissions F U).card = (F.filter (fun A => A.card = 7)).card := by
  classical
  have eq : (nineSevenOmissions F U).image (U \ ·) = F.filter (fun A => A.card = 7) := by
    ext B
    constructor
    · intro hb
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hb
      obtain ⟨aU,a2,hF⟩ := (mem_nineSevenOmissions F U A).mp hA
      exact mem_filter.mpr ⟨hF,by rw [card_sdiff_of_subset aU,hU,a2]⟩
    · intro hb
      obtain ⟨hB,b7⟩ := mem_filter.mp hb
      have bU := hsub _ hB
      refine mem_image.mpr ⟨U \ B,(mem_nineSevenOmissions F U _).mpr ⟨sdiff_subset,?_,?_⟩,?_⟩
      · rw [card_sdiff_of_subset bU,hU,b7]
      · rwa [Finset.sdiff_sdiff_eq_self bU]
      · exact Finset.sdiff_sdiff_eq_self bU
  rw [← eq]
  symm
  apply card_image_of_injOn
  intro A ha B hb e
  have aU := ((mem_nineSevenOmissions F U A).mp ha).1
  have bU := ((mem_nineSevenOmissions F U B).mp hb).1
  have q := congrArg (U \ ·) e
  rwa [Finset.sdiff_sdiff_eq_self aU,Finset.sdiff_sdiff_eq_self bU] at q

/-- An unmarked point belongs to at most one omitted pair. Otherwise the
two corresponding seven-sets would generate the missing octic by union. -/
theorem omission_pairs_share_only_marked
    (F : Finset (Finset V)) (U : Finset V)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (A B : Finset V) (ha : A ∈ nineSevenOmissions F U) (hb : B ∈ nineSevenOmissions F U)
    (ab : A ≠ B) :
    A ∩ B ⊆ U.filter (fun x => U.erase x ∈ F) := by
  classical
  obtain ⟨aU,a2,af⟩ := (mem_nineSevenOmissions F U _).mp ha
  obtain ⟨bU,b2,bf⟩ := (mem_nineSevenOmissions F U _).mp hb
  have small : (A ∩ B).card ≤ 1 := by
    by_contra! q
    have e : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have f : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ab (e.symm.trans f)
  intro x hx
  have xA := (mem_inter.mp hx).1
  have xU := aU xA
  have h : {x} = A ∩ B :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by rw [card_singleton]; exact small)
  have e : U.erase x = (U \ A) ∪ (U \ B) := by
    ext x'
    have q : x' ∈ A ∩ B ↔ x' = x := by rw [← h,mem_singleton]
    rw [mem_inter] at q
    simp only [mem_erase,mem_union,mem_sdiff]
    tauto
  exact mem_filter.mpr ⟨xU,e.symm ▸ hu _ af _ bf⟩

/-- For each mark, gather its neighbours from outside the mark set. -/
def sevenOmissionLeaves (E : Finset (Finset V)) (U X : Finset V) (x : V) : Finset V :=
  (U \ X).filter fun y => {x,y} ∈ E

def sevenOmissionMatching (E : Finset (Finset V)) (X : Finset V) : Finset (Finset V) :=
  E.filter fun P => Disjoint P X

private theorem disjoint_of_omission_pair_inter
    (E : Finset (Finset V)) (X : Finset V)
    (hedge : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → A ∩ B ⊆ X)
    {A B : Finset V} (aE : A ∈ E) (bE : B ∈ E) (ab : A ≠ B)
    (h : Disjoint A X ∨ Disjoint B X) : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro x xa xb
  have xX := hedge _ aE _ bE ab (mem_inter.mpr ⟨xa,xb⟩)
  exact h.elim (fun h => Finset.disjoint_left.mp h xa xX) (fun h => Finset.disjoint_left.mp h xb xX)

theorem sevenOmissionLeaves_disjoint
    (E : Finset (Finset V)) (U X : Finset V)
    (hedge : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → A ∩ B ⊆ X)
    {i j : V} (iX : i ∈ X) (_jX : j ∈ X) (ij : i ≠ j) :
    Disjoint (sevenOmissionLeaves E U X i) (sevenOmissionLeaves E U X j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro y ha hb
  obtain ⟨wy,ea⟩ := mem_filter.mp ha
  obtain ⟨_,eb⟩ := mem_filter.mp hb
  have nX := (mem_sdiff.mp wy).2
  have ne : ({i,y} : Finset V) ≠ {j,y} := by
    intro h
    have t : i ∈ ({j,y} : Finset V) := h ▸ (mem_insert_self i _)
    rw [mem_insert,mem_singleton] at t
    exact t.elim ij (fun h => nX (h ▸ iX))
  exact nX (hedge _ ea _ eb ne (by simp))

theorem sevenOmissionMatching_disjoint
    (E : Finset (Finset V)) (X : Finset V)
    (hedge : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → A ∩ B ⊆ X)
    {A B : Finset V}
    (ha : A ∈ sevenOmissionMatching E X) (hb : B ∈ sevenOmissionMatching E X) (h : A ≠ B) :
    Disjoint A B :=
  disjoint_of_omission_pair_inter E X hedge (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
    (Or.inl (mem_filter.mp ha).2)

theorem sevenOmissionLeaves_matching_disjoint
    (E : Finset (Finset V)) (U X : Finset V)
    (hedge : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → A ∩ B ⊆ X)
    {i : V} (iX : i ∈ X) {A : Finset V} (ha : A ∈ sevenOmissionMatching E X) :
    Disjoint (sevenOmissionLeaves E U X i) A := by
  classical
  apply Finset.disjoint_left.mpr
  intro y hy ya
  obtain ⟨wy,ey⟩ := mem_filter.mp hy
  have af := mem_filter.mp ha
  have e : ({i,y} : Finset V) ≠ A := by
    intro eq
    exact Finset.disjoint_left.mp af.2 (eq ▸ mem_insert_self i _) iX
  exact (mem_sdiff.mp wy).2 (hedge _ ey _ af.1 e (by simp [ya]))

#print axioms nineSevenOmissions_card
#print axioms omission_pairs_share_only_marked
#print axioms sevenOmissionLeaves_matching_disjoint
end UnionClosedBoundary
