import CardinalitySevenSeventeenTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem four_partners (T : Finset (Finset V)) (W A : Finset V)
    (ha : A ∈ T) (ht : ∀ X ∈ T, X ⊆ W ∧ X.card = 3) :
    (T.filter (fun X => (A ∪ X).card = 4)).card ≤ 3*(W.card - 3) := by
  classical
  have ha3 := (ht A ha).2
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

/-- Each anchor's rank-five partners are counted with their union and
one shared point. Rank-six partners are uniquely determined by their union. -/
theorem tripleFamily_multirank_anchor (T R S : Finset (Finset V)) (U A : Finset V)
    (hU : U.card = 7) (ha : A ∈ T)
    (ht : ∀ X ∈ T, X ⊆ U ∧ X.card = 3)
    (hr : ∀ C ∈ R, C.card = 5) (hs : ∀ C ∈ S, C.card = 6)
    (hu : ∀ X ∈ T, X ≠ A → (A ∪ X).card = 4 ∨ A ∪ X ∈ R ∨ A ∪ X ∈ S) :
    T.card ≤ 13 + S.card + 3 * (R.filter (fun C => A ⊆ C)).card := by
  classical
  let T4 := T.filter (fun X => (A ∪ X).card = 4)
  let T5 := T.filter (fun X => A ∪ X ∈ R)
  let T6 := T.filter (fun X => A ∪ X ∈ S)
  let RA := R.filter (fun C => A ⊆ C)
  have ha3 := (ht A ha).2
  have h4 : T4.card ≤ 12 := by
    have := four_partners T U A ha ht
    simpa [T4,hU] using this
  have h5 : T5.card ≤ 3 * RA.card := by
    calc
      T5.card ≤ (RA ×ˢ (A.powersetCard 1)).card := by
        apply card_le_card_of_injOn (fun X => (A ∪ X,A ∩ X))
        · intro X hx
          obtain ⟨hxT,hxR⟩ := mem_filter.mp hx
          have j := card_union_add_card_inter A X
          have hA1 : (A ∩ X).card = 1 := by rw [hr _ hxR,ha3,(ht X hxT).2] at j; omega
          exact mem_product.mpr ⟨mem_filter.mpr ⟨hxR,subset_union_left⟩,
            mem_powersetCard.mpr ⟨inter_subset_left,hA1⟩⟩
        · intro X _ Y _ eq
          have eU := congrArg Prod.fst eq
          have eI := congrArg Prod.snd eq
          change A ∪ X = A ∪ Y at eU
          change A ∩ X = A ∩ Y at eI
          ext x
          by_cases hxa : x ∈ A
          · have e := congrArg (fun Z : Finset V => x ∈ Z) eI
            simpa [mem_inter,hxa] using iff_of_eq e
          · have e := congrArg (fun Z : Finset V => x ∈ Z) eU
            simpa [mem_union,hxa] using iff_of_eq e
      _ = _ := by
        rw [card_product,card_powersetCard,ha3]
        norm_num [Nat.choose,mul_comm]
  have h6 : T6.card ≤ S.card := by
    apply card_le_card_of_injOn (fun X => A ∪ X)
    · exact fun X hx => (mem_filter.mp hx).2
    · intro X hx Y hy hh
      have recover (Z : Finset V) (hz : Z ∈ T6) : Z = (A ∪ Z) \ A := by
        obtain ⟨hzT,hzS⟩ := mem_filter.mp hz
        have j := card_union_add_card_inter A Z
        rw [hs _ hzS,ha3,(ht Z hzT).2] at j
        have hn : A ∩ Z = ∅ := card_eq_zero.mp (by omega)
        ext x
        rw [mem_sdiff,mem_union]
        constructor
        · intro hz
          refine ⟨Or.inr hz,fun ha' => ?_⟩
          have hh : x ∈ A ∩ Z := mem_inter.mpr ⟨ha',hz⟩
          simp [hn] at hh
        · rintro ⟨h,hA⟩
          exact h.resolve_left hA
      change A ∪ X = A ∪ Y at hh
      exact (recover X hx).trans (hh.symm ▸ (recover Y hy).symm)
  have cov : T ⊆ insert A (T4 ∪ T5 ∪ T6) := by
    intro X hx
    by_cases he : X = A
    · exact mem_insert.mpr (Or.inl he)
    · rcases hu X hx he with h|h|h
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_union.mpr
          (Or.inl (mem_filter.mpr ⟨hx,h⟩))))))
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_union.mpr
          (Or.inr (mem_filter.mpr ⟨hx,h⟩))))))
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,h⟩))))
  have h := card_le_card cov
  have hi := card_insert_le (s := T4 ∪ T5 ∪ T6) A
  have h45 := card_union_le T4 T5
  have h456 := card_union_le (T4 ∪ T5) T6
  change T.card ≤ 13 + S.card + 3*RA.card
  omega

/-- Count the anchor inequalities over all triples. Each five-set can
contain at most ten triples, so the mean number of five-set containers
per triple is at most ten times its layer size divided by the triple count. -/
theorem tripleFamily_average_anchor (T R S : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 7)
    (ht : ∀ X ∈ T, X ⊆ U ∧ X.card = 3)
    (hr : ∀ C ∈ R, C.card = 5) (hs : ∀ C ∈ S, C.card = 6)
    (hu : ∀ A ∈ T, ∀ X ∈ T, X ≠ A → (A ∪ X).card = 4 ∨ A ∪ X ∈ R ∨ A ∪ X ∈ S) :
    T.card*T.card ≤ (13+S.card)*T.card + 30*R.card := by
  classical
  have per (A : Finset V) (ha : A ∈ T) := tripleFamily_multirank_anchor T R S U A hU ha ht hr hs (hu A ha)
  have p := sum_le_sum per
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at p
  have swap : (∑ A ∈ T, (R.filter (fun C => A ⊆ C)).card) =
      ∑ C ∈ R, (T.filter (fun A => A ⊆ C)).card := by
    have f (A : Finset V) : (R.filter (fun C => A ⊆ C)).card =
        ∑ C ∈ R, if A ⊆ C then 1 else 0 := by
      rw [← sum_filter]
      simp
    have g (C : Finset V) : (T.filter (fun A => A ⊆ C)).card =
        ∑ A ∈ T, if A ⊆ C then 1 else 0 := by
      rw [← sum_filter]
      simp
    simp only [f,g,sum_comm (s := T) (t := R)]
  have sc : (∑ C ∈ R, (T.filter (fun A => A ⊆ C)).card) ≤ R.card*10 := by
    calc
      _ ≤ ∑ _ ∈ R, 10 := by
        apply sum_le_sum
        intro C hC
        calc
          _ ≤ (C.powersetCard 3).card := card_le_card (fun A ha =>
            mem_powersetCard.mpr ⟨(mem_filter.mp ha).2,(ht A (mem_filter.mp ha).1).2⟩)
          _ = 10 := by rw [card_powersetCard,hr C hC]; decide
      _ = _ := by simp
  change T.card*T.card ≤ T.card*(13+S.card) +
    3*(∑ A ∈ T, (R.filter (fun C => A ⊆ C)).card) at p
  rw [swap,Nat.mul_comm T.card (13+S.card)] at p
  have hm := Nat.mul_le_mul_left 3 sc
  exact p.trans (Nat.add_le_add_left (by omega) _)

#print axioms tripleFamily_average_anchor
end UnionClosedBoundary
