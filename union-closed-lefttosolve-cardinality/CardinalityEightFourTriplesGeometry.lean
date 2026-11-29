import CardinalityEightFourTriplesResidual
import CardinalityEightFourTriplesSeven

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A four-set contained in an eight-set has only one four-set union partner
whose union can be the entire eight-set. -/
private theorem full_partner (U A B : Finset V)
    (hu : U.card = 8) (ha : A.card = 4) (hb : B.card = 4)
    (h : A ∪ B = U) : B = U \ A := by
  have hj := card_union_add_card_inter A B
  rw [h,hu,ha,hb] at hj
  have h0 : (A ∩ B).card = 0 := by omega
  have he := card_eq_zero.mp h0
  ext x
  rw [mem_sdiff,← h,mem_union]
  constructor
  · intro hx
    refine ⟨Or.inr hx,fun hx' => ?_⟩
    have : x ∈ A ∩ B := mem_inter.mpr ⟨hx',hx⟩
    simp [he] at this
  · rintro ⟨hx,hna⟩
    exact hx.resolve_left hna


/-- Small range of possible proper unions forces a small four-uniform family. -/
theorem fourFamily_one_six_one_five (D : Finset (Finset V)) (U B C : Finset V)
    (hu : U.card = 8) (hb : B.card ≤ 5) (hc : C.card = 6)
    (hD : ∀ A ∈ D, A.card = 4)
    (hunion : ∀ A ∈ D, ∀ X ∈ D, A ≠ X →
      A ∪ X = U ∨ A ∪ X = B ∨ A ∪ X = C) : D.card ≤ 8 := by
  classical
  have fourcap (Q : Finset (Finset V)) (K : Finset V)
      (hs : Q ⊆ D) (hq : ∀ X ∈ Q, X ⊆ K) (hk : K.card ≤ 5) : Q.card ≤ 5 := by
    have hh : Q ⊆ K.powersetCard 4 :=
      fun X hx => mem_powersetCard.mpr ⟨hq X hx,hD X (hs hx)⟩
    calc
      Q.card ≤ (K.powersetCard 4).card := card_le_card hh
      _ = K.card.choose 4 := card_powersetCard _ _
      _ ≤ (5 : ℕ).choose 4 := Nat.choose_le_choose _ hk
      _ = 5 := by decide
  have small_of_outside (A : Finset V) (ha : A ∈ D) (hna : ¬ A ⊆ C) : D.card ≤ 7 := by
    let E := D.filter (fun X => X ⊆ B)
    have he := fourcap E B (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2) hb
    have hcov : D ⊆ insert A (insert (U \ A) E) := by
      intro X hx
      by_cases hAX : A = X
      · exact mem_insert.mpr (Or.inl hAX.symm)
      · rcases hunion A ha X hx hAX with h|h|h
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl
            (full_partner U A X hu (hD A ha) (hD X hx) h))))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
            (mem_filter.mpr ⟨hx,h ▸ subset_union_right⟩))))
        · exact (hna (h ▸ subset_union_left)).elim
    have hh := card_le_card hcov
    have h2 := card_insert_le (s := E) (U \ A)
    have h1 := card_insert_le (s := insert (U \ A) E) A
    omega
  by_contra hn
  have inC (X : Finset V) (hx : X ∈ D) : X ⊆ C := by
    by_contra hi
    have := small_of_outside X hx hi
    omega
  let E := D.filter (fun X => X ⊆ B)
  let W := D.filter (fun X => ¬ X ⊆ B)
  have ecap := fourcap E B (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2) hb
  have wf (X : Finset V) (hx : X ∈ W) : (C \ X).card = 2 := by
    have hd := (mem_filter.mp hx).1
    rw [card_sdiff_of_subset (inC X hd), hc, hD X hd]
  have hdis : (↑W : Set (Finset V)).PairwiseDisjoint (fun X => C \ X) := by
    intro X hx Y hy hXY
    have hx' : X ∈ W := mem_coe.mp hx
    have hy' : Y ∈ W := mem_coe.mp hy
    obtain ⟨hxD,hxB⟩ := mem_filter.mp hx'
    obtain ⟨hyD,_⟩ := mem_filter.mp hy'
    have hh : X ∪ Y = C := by
      rcases hunion X hxD Y hyD hXY with h|h|h
      · have sub : U ⊆ C := h ▸ union_subset (inC X hxD) (inC Y hyD)
        have := card_le_card sub
        omega
      · exact (hxB (h ▸ subset_union_left)).elim
      · exact h
    apply disjoint_left.mpr
    intro x hxC hyC
    obtain ⟨hxC,hxX⟩ := mem_sdiff.mp hxC
    obtain ⟨_,hxY⟩ := mem_sdiff.mp hyC
    rw [← hh] at hxC
    exact (mem_union.mp hxC).elim hxX hxY
  have hsum : (W.biUnion (fun X => C \ X)).card = W.card * 2 := by
    rw [card_biUnion hdis]
    simp [sum_congr rfl wf]
  have hbound : (W.biUnion (fun X => C \ X)).card ≤ C.card := by
    apply card_le_card
    intro x hx
    obtain ⟨X,_,h⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp h).1
  have hsumD := card_filter_add_card_filter_not (s := D) (fun X => X ⊆ B)
  change E.card + W.card = D.card at hsumD
  omega

/-- If there are only two possible rank-five unions and no rank-six or
rank-seven union, at least three four-sets must lie in a single five-set. -/
theorem fourFamily_no_six_two_fives (D R : Finset (Finset V)) (U : Finset V)
    (hu : U.card = 8) (hq : 3 ≤ D.card) (hr : R.card ≤ 2)
    (hD : ∀ A ∈ D, A.card = 4)
    (hR : ∀ B ∈ R, B.card = 5)
    (hunion : ∀ A ∈ D, ∀ X ∈ D, A ≠ X → A ∪ X = U ∨ A ∪ X ∈ R) :
    ∃ C ∈ R, ∀ A ∈ D, A ⊆ C := by
  classical
  have hfull (A : Finset V) (ha : A ∈ D) (B : Finset V) (hb : B ∈ D)
      (hne : A ≠ B) : A ∪ B ≠ U := by
    intro hAB
    have hbA := full_partner U A B hu (hD A ha) (hD B hb) hAB
    have haB := full_partner U B A hu (hD B hb) (hD A ha) (by rw [union_comm,hAB])
    have hx : (D \ {A,B}).Nonempty := by
      apply card_pos.mp
      have h2 : ({A,B} : Finset (Finset V)).card ≤ 2 := by
        simpa using card_insert_le (s := ({B} : Finset (Finset V))) A
      have := card_sdiff_add_card_inter D ({A,B} : Finset (Finset V))
      have := card_le_card (inter_subset_right (s₁ := D) (s₂ := ({A,B} : Finset (Finset V))))
      omega
    obtain ⟨X,hX⟩ := hx
    obtain ⟨hxD,hxneq⟩ := mem_sdiff.mp hX
    have hXA : X ≠ A := by
      intro e
      exact hxneq (mem_insert.mpr (Or.inl e))
    have hXB : X ≠ B := by
      intro e
      exact hxneq (mem_insert.mpr (Or.inr (mem_singleton.mpr e)))
    have hAX : A ∪ X ∈ R := by
      rcases hunion A ha X hxD hXA.symm with h|h
      · exact (hXB ((full_partner U A X hu (hD A ha) (hD X hxD) h).trans hbA.symm)).elim
      · exact h
    have hBX : B ∪ X ∈ R := by
      rcases hunion B hb X hxD hXB.symm with h|h
      · exact (hXA ((full_partner U B X hu (hD B hb) (hD X hxD) h).trans haB.symm)).elim
      · exact h
    have hAXi := card_union_add_card_inter A X
    have hBXi := card_union_add_card_inter B X
    rw [hR _ hAX,hD _ ha,hD _ hxD] at hAXi
    rw [hR _ hBX,hD _ hb,hD _ hxD] at hBXi
    have hd : Disjoint (A ∩ X) (B ∩ X) := by
      apply disjoint_left.mpr
      intro x hxA hxB
      have hxa := (mem_inter.mp hxA).1
      have hxb := (mem_inter.mp hxB).1
      rw [hbA] at hxb
      exact (mem_sdiff.mp hxb).2 hxa
    have hL := card_le_card (union_subset (inter_subset_right (s₁ := A) (s₂ := X))
      (inter_subset_right (s₁ := B) (s₂ := X)))
    rw [card_union_of_disjoint hd,hD _ hxD] at hL
    omega
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < D.card by omega)
  have hnon : (D.erase A).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨B,hB⟩ := hnon
  obtain ⟨hne,hb⟩ := mem_erase.mp hB
  let C := A ∪ B
  have hc : C ∈ R := (hunion A ha B hb hne.symm).resolve_left (hfull A ha B hb hne.symm)
  refine ⟨C,hc,?_⟩
  intro X hx
  by_contra hn
  have hnA : A ≠ X := fun e => hn (e ▸ subset_union_left)
  have hnB : B ≠ X := fun e => hn (e ▸ subset_union_right)
  have rAX := (hunion A ha X hx hnA).resolve_left (hfull A ha X hx hnA)
  have rBX := (hunion B hb X hx hnB).resolve_left (hfull B hb X hx hnB)
  have hR1 : (R.erase C).card ≤ 1 := by rw [card_erase_of_mem hc]; omega
  have heq : A ∪ X = B ∪ X := card_le_one.mp hR1 _ (mem_erase.mpr
    ⟨fun eq => hn (eq ▸ subset_union_right),rAX⟩) _ (mem_erase.mpr
    ⟨fun eq => hn (eq ▸ subset_union_right),rBX⟩)
  have hsub : C ⊆ A ∪ X :=
    union_subset subset_union_left (heq.symm ▸ subset_union_left)
  have he := eq_of_subset_of_card_le hsub (by rw [hR _ hc,hR _ rAX])
  exact hn (he.symm ▸ subset_union_right)

#print axioms fourFamily_one_six_one_five
#print axioms fourFamily_no_six_two_fives

end UnionClosedBoundary
