import CardinalitySmall
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A family of triples whose pairwise intersections have size at least
two either has a common pair or fits in a four-point set. -/
theorem two_intersecting_triples_bound
    (T : Finset (Finset V)) (U : Finset V)
    (ht : ∀ A∈T, A⊆U ∧ A.card=3)
    (hi : ∀ A∈T, ∀ B∈T, 2≤(A∩B).card) :
    T.card ≤ max 4 (U.card-2) := by
  classical
  by_cases small : T.card≤4
  · exact small.trans (le_max_left ..)
  obtain ⟨A,aT,B,bT,ne⟩ := one_lt_card.mp (show 1<T.card by omega)
  let X := A∩B
  let D := A∪B
  have X2 : X.card=2 := by
    change (A∩B).card=2
    have lo := hi A aT B bT
    have le := card_le_card (inter_subset_left : A∩B⊆A)
    have a3 := (ht A aT).2
    have b3 := (ht B bT).2
    have n3 : (A∩B).card≠3 := by
      intro e
      have xA : A∩B=A := eq_of_subset_of_card_le inter_subset_left (by rw [a3,e])
      have xB : A∩B=B := eq_of_subset_of_card_le inter_subset_right (by rw [b3,e])
      exact ne (xA.symm.trans xB)
    omega
  have D4 : D.card=4 := by
    have e := card_union_add_card_inter A B
    change D.card+X.card=A.card+B.card at e
    rw [X2,(ht A aT).2,(ht B bT).2] at e
    omega
  have XD : X⊆D := inter_subset_left.trans subset_union_left
  have XU : X⊆U := inter_subset_left.trans (ht A aT).1
  have inside_of_omit (C : Finset V) (cT : C∈T) (om : ¬X⊆C) : C⊆D := by
    have cx : (C∩X).card<2 := by
      by_contra! e
      have h : C∩X=X := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact om (h ▸ inter_subset_left)
    have area := card_union_add_card_inter (C∩A) (C∩B)
    have he : (C∩A)∩(C∩B)=C∩X := by
      ext x
      simp only [X,mem_inter]
      tauto
    rw [←inter_union_distrib_left,he] at area
    change (C∩D).card+(C∩X).card=(C∩A).card+(C∩B).card at area
    have hA := hi C cT A aT
    have hB := hi C cT B bT
    have c3 := (ht C cT).2
    have e : C∩D=C := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact e ▸ inter_subset_right
  by_cases common : ∀ C∈T, X⊆C
  · let R := T.image (fun C => C \ X)
    have same : R.card=T.card := by
      apply card_image_of_injOn
      intro C cT P pT e
      have g := congrArg (fun W => W∪X) e
      simpa only [sdiff_union_of_subset (common C cT),sdiff_union_of_subset (common P pT)] using g
    have cap : R ⊆ (U \ X).powersetCard 1 := by
      intro E eR
      obtain ⟨C,cT,rfl⟩ := mem_image.mp eR
      apply mem_powersetCard.mpr
      refine ⟨sdiff_subset_sdiff (ht C cT).1 Subset.rfl,?_⟩
      rw [card_sdiff_of_subset (common C cT),(ht C cT).2,X2]
    have lim := card_le_card cap
    rw [same,card_powersetCard,Nat.choose_one_right,card_sdiff_of_subset XU,X2] at lim
    exact lim.trans (le_max_right ..)
  push Not at common
  obtain ⟨C,cT,om⟩ := common
  have CD := inside_of_omit C cT om
  have all (P : Finset V) (pT : P∈T) : P⊆D := by
    by_contra! n
    have xP : X⊆P := by
      by_contra! h
      exact n (inside_of_omit P pT h)
    have q : P∩D = X := by
      symm
      apply eq_of_subset_of_card_le (subset_inter xP XD)
      have h : (P∩D).card<P.card := by
        by_contra! le
        have e : P∩D=P := eq_of_subset_of_card_le inter_subset_left le
        exact n (e ▸ inter_subset_right)
      rw [X2]
      have p3 := (ht P pT).2
      omega
    have cap : P∩C⊆X∩C := by
      intro t tPC
      obtain ⟨tp,tc⟩ := mem_inter.mp tPC
      exact mem_inter.mpr ⟨q ▸ mem_inter.mpr ⟨tp,CD tc⟩,tc⟩
    have lo := hi P pT C cT
    have lt := card_le_card cap
    have ex : X∩C=X := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact om (ex ▸ inter_subset_right)
  have cap : T ⊆ D.powersetCard 3 := fun C cT => mem_powersetCard.mpr ⟨all C cT,(ht C cT).2⟩
  have lim := card_le_card cap
  rw [card_powersetCard,D4] at lim
  exact lim.trans (le_max_left ..)

theorem six_two_intersecting_triples_le_four
    (T : Finset (Finset V)) (D : Finset V) (hD : D.card=6)
    (ht : ∀ A∈T, A⊆D ∧ A.card=3)
    (hi : ∀ A∈T, ∀ B∈T, 2≤(A∩B).card) :
    T.card≤4 := by
  have h := two_intersecting_triples_bound T D ht hi
  rwa [hD] at h

#print axioms two_intersecting_triples_bound
#print axioms six_two_intersecting_triples_le_four
end UnionClosedBoundary
