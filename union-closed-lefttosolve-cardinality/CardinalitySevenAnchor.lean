import CardinalitySevenNoSix

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Around a fixed triple, a partner that witnesses a four-union is
encoded by two points in the anchor and one outside. A fixed six-union
has only one disjoint partner, present only if the anchor lies inside. -/
theorem tripleFamily_anchor_bound (T : Finset (Finset V)) (W A C : Finset V)
    (ha : A ∈ T) (hc : C.card = 6)
    (ht : ∀ X ∈ T, X ⊆ W ∧ X.card = 3)
    (hu : ∀ X ∈ T, X ≠ A → (A ∪ X).card = 4 ∨ A ∪ X = C) :
    T.card ≤ 1 + 3*(W.card - 3) + (if A ⊆ C then 1 else 0) := by
  classical
  let T4 := T.filter (fun X => (A ∪ X).card = 4)
  let Extra : Finset (Finset V) := if A ⊆ C then {C \ A} else ∅
  have ha3 := (ht A ha).2
  have h4 : T4.card ≤ 3*(W.card - 3) := by
    calc
      _ ≤ ((A.powersetCard 2) ×ˢ ((W \ A).powersetCard 1)).card := by
        apply card_le_card_of_injOn (fun X => (A ∩ X,X \ A))
        · intro X hX
          obtain ⟨hx,h4⟩ := mem_filter.mp hX
          have hX3 := (ht X hx).2
          have hAX := card_union_add_card_inter A X
          have hXd := card_sdiff_add_card_inter X A
          rw [inter_comm X A] at hXd
          have hi2 : (A ∩ X).card = 2 := by omega
          have hd1 : (X \ A).card = 1 := by omega
          exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hi2⟩,
            mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left A (ht X hx).1,hd1⟩⟩
        · intro X _ Y _ h
          have hi := congrArg Prod.fst h
          have hd := congrArg Prod.snd h
          change A ∩ X = A ∩ Y at hi
          change X \ A = Y \ A at hd
          ext x
          by_cases hx : x ∈ A
          · have e := congrArg (fun Z : Finset V => x ∈ Z) hi
            simpa [mem_inter,hx] using iff_of_eq e
          · have e := congrArg (fun Z : Finset V => x ∈ Z) hd
            simpa [mem_sdiff,hx] using iff_of_eq e
      _ = _ := by
        rw [card_product,card_powersetCard,card_powersetCard,ha3,
          card_sdiff_of_subset (ht A ha).1,ha3]
        simp [Nat.choose_one_right,Nat.choose]
  have hExtra : Extra.card = if A ⊆ C then 1 else 0 := by
    dsimp only [Extra]
    split <;> simp
  have cov : T ⊆ insert A (T4 ∪ Extra) := by
    intro X hx
    by_cases ex : X = A
    · exact mem_insert.mpr (Or.inl ex)
    · rcases hu X hx ex with h|h
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h⟩))))
      · have hint := card_union_add_card_inter A X
        have h3 := (ht X hx).2
        rw [h,hc,ha3,h3] at hint
        have hnil : A ∩ X = ∅ := card_eq_zero.mp (by omega)
        have hAC : A ⊆ C := h ▸ subset_union_left
        have he : X = C \ A := by
          apply eq_of_subset_of_card_le
          · intro x hx
            refine mem_sdiff.mpr ⟨(show X ⊆ C from h ▸ subset_union_right) hx,fun hA => ?_⟩
            have h' : x ∈ A ∩ X := mem_inter.mpr ⟨hA,hx⟩
            simp [hnil] at h'
          · rw [card_sdiff_of_subset hAC,hc,ha3,h3]
        exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (by simp [Extra,hAC,he]))))
  have hT := card_le_card cov
  have hI := card_insert_le (s := T4 ∪ Extra) A
  have hP := card_union_le T4 Extra
  omega

#print axioms tripleFamily_anchor_bound
end UnionClosedBoundary
