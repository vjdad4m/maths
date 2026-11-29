import CardinalitySixTwoIntersectingTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- On a six-set with no contained quintic, the net loss from triples
after crediting quartics is at most six. -/
theorem six_inside_no_five_triple_quad_caps
    (F : Finset (Finset V)) (D : Finset V)
    (hD : D.card = 6)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h5 : ∀ A ∈ F, A ⊆ D → A.card ≠ 5) :
    (F.filter (fun A => A ⊆ D ∧ A.card = 3)).card ≤ 4 ∧
      (F.filter (fun A => A ⊆ D ∧ A.card = 4)).card ≤ 3 := by
  classical
  let T := F.filter (fun A => A ⊆ D ∧ A.card = 3)
  let Q := F.filter (fun A => A ⊆ D ∧ A.card = 4)
  change T.card ≤ 4 ∧ Q.card ≤ 3
  constructor
  · by_cases hsmall : T.card ≤ 2
    · omega
    have i (A B : Finset V) (ha : A ∈ T) (hb : B ∈ T) : (A ∩ B).card ≠ 1 := by
      obtain ⟨haf,has,ha3⟩ := mem_filter.mp ha
      obtain ⟨hbf,hbs,hb3⟩ := mem_filter.mp hb
      intro hi
      have hInt := card_union_add_card_inter A B
      exact h5 _ (hu _ haf _ hbf) (union_subset has hbs) (by omega)
    have notDis (A B : Finset V) (ha : A ∈ T) (hb : B ∈ T) : (A ∩ B).card ≠ 0 := by
      intro hz
      obtain ⟨_,aD,a3⟩ := mem_filter.mp ha
      obtain ⟨_,bD,b3⟩ := mem_filter.mp hb
      have hab := card_union_add_card_inter A B
      have hAB : A ∪ B = D := eq_of_subset_of_card_le (union_subset aD bD) (by omega)
      have hAB' : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)
      have two : T ⊆ {A,B} := by
        intro C hC
        obtain ⟨_,hCD,hC3⟩ := mem_filter.mp hC
        have hpart : (C ∩ A) ∪ (C ∩ B) = C := by
          ext t
          constructor
          · intro h
            exact (mem_union.mp h).elim (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1)
          · intro h
            exact (mem_union.mp (hAB.symm ▸ hCD h)).elim
              (fun ha => mem_union_left _ (mem_inter.mpr ⟨h,ha⟩))
              (fun hb => mem_union_right _ (mem_inter.mpr ⟨h,hb⟩))
        have hd : Disjoint (C ∩ A) (C ∩ B) :=
          hAB'.mono inter_subset_right inter_subset_right
        have pair := card_union_of_disjoint hd
        rw [hpart,hC3] at pair
        have hn1 := i C A hC ha
        have hn2 := i C B hC hb
        have hh : C ⊆ A ∨ C ⊆ B := by
          rcases (show (C ∩ A).card = 3 ∨ (C ∩ B).card = 3 by omega) with e|e
          · have g : C ∩ A = C := eq_of_subset_of_card_le inter_subset_left (by omega)
            exact Or.inl (g ▸ inter_subset_right)
          · have g : C ∩ B = C := eq_of_subset_of_card_le inter_subset_left (by omega)
            exact Or.inr (g ▸ inter_subset_right)
        exact mem_insert.mpr (hh.imp (fun h => eq_of_subset_of_card_le h (by omega))
          (fun h => mem_singleton.mpr (eq_of_subset_of_card_le h (by omega))))
      have h := card_le_card two
      have h2 : ({A,B} : Finset (Finset V)).card ≤ 2 := card_insert_le _ _
      omega
    have hi (A B : Finset V) (ha : A ∈ T) (hb : B ∈ T) : 2 ≤ (A ∩ B).card := by
      have h := i A B ha hb
      have hn := notDis A B ha hb
      omega
    exact six_two_intersecting_triples_le_four T D hD (fun A ha => (mem_filter.mp ha).2)
      (fun A ha B hb => hi A B ha hb)
  · let R := Q.image (fun A => D \ A)
    have hcard : R.card = Q.card := by
      apply card_image_of_injOn
      intro A ha B hb h
      have hAD := (mem_filter.mp ha).2.1
      have hBD := (mem_filter.mp hb).2.1
      have e := congrArg (fun X => D \ X) h
      change D \ (D \ A) = D \ (D \ B) at e
      rwa [Finset.sdiff_sdiff_eq_self hAD,Finset.sdiff_sdiff_eq_self hBD] at e
    have r2 (A : Finset V) (ha : A ∈ R) : A.card = 2 := by
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
      obtain ⟨_,hBD,hB4⟩ := mem_filter.mp hB
      rw [card_sdiff_of_subset hBD,hD,hB4]
    have hp : (R : Set (Finset V)).PairwiseDisjoint id := by
      intro A hA B hB hne
      obtain ⟨X,hX,eX⟩ := mem_image.mp hA
      obtain ⟨Y,hY,eY⟩ := mem_image.mp hB
      obtain ⟨xf,xd,x4⟩ := mem_filter.mp hX
      obtain ⟨yf,yd,y4⟩ := mem_filter.mp hY
      have hXY : X ≠ Y := fun e => hne (eX.symm.trans (e ▸ eY))
      have i := card_union_add_card_inter X Y
      have hmax := card_le_card (union_subset xd yd)
      have h5' := h5 _ (hu _ xf _ yf) (union_subset xd yd)
      have hlt : 4 < (X ∪ Y).card := by
        by_contra! h
        have ex : X = X ∪ Y := eq_of_subset_of_card_le subset_union_left (by omega)
        have ey : Y = X ∪ Y := eq_of_subset_of_card_le subset_union_right (by omega)
        exact hXY (ex.trans ey.symm)
      have he : X ∪ Y = D := eq_of_subset_of_card_le (union_subset xd yd) (by omega)
      apply disjoint_left.mpr
      intro z az bz
      have az' := mem_sdiff.mp (eX.symm ▸ az)
      have bz' := mem_sdiff.mp (eY.symm ▸ bz)
      exact (mem_union.mp (he.symm ▸ az'.1)).elim az'.2 bz'.2
    have hs : R.biUnion id ⊆ D := by
      intro i hi
      obtain ⟨A,hA,hi⟩ := mem_biUnion.mp hi
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      exact (mem_sdiff.mp hi).1
    have hh := card_le_card hs
    rw [card_biUnion hp,hD] at hh
    have hsum : ∑ A ∈ R, (id A).card = R.card*2 := by
      calc
        _ = ∑ _A ∈ R, 2 := sum_congr rfl r2
        _ = _ := by simp
    rw [hsum,hcard] at hh
    omega

#print axioms six_inside_no_five_triple_quad_caps
end UnionClosedBoundary
