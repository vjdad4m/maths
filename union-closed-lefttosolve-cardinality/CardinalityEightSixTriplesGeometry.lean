import CardinalityEightFourTriplesResidual
import CardinalityEightFourTriplesSeven

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A four-set contained in an eight-set has only one four-set union partner
whose union can be the entire eight-set. -/
private theorem fullPartner (U A B : Finset V)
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

/-- If all four-sets fit in a six-set and at most five five-sets can occur as
their unions, a complement-edge count bounds the four-sets. Complement edges at any
point outside the designated high-degree set are unique. -/
theorem fourFamily_inside_six_rank_budget (D R : Finset (Finset V)) (C : Finset V)
    (hc : C.card = 6) (hr : R.card ≤ 5)
    (hd : ∀ A ∈ D, A ⊆ C ∧ A.card = 4)
    (hu : ∀ A ∈ D, ∀ B ∈ D, (A ∪ B).card = 5 → A ∪ B ∈ R) :
    D.card ≤ (if R.card = 0 then 3 else R.card.choose 2 + (6-R.card)) := by
  classical
  let H := C.filter (fun x => C.erase x ∈ R)
  have hHC : H ⊆ C := filter_subset _ _
  have hH : H.card ≤ R.card := by
    apply card_le_card_of_injOn (fun x => C.erase x)
    · exact fun x hx => (mem_filter.mp hx).2
    · intro x hx y hy hxy
      change C.erase x = C.erase y at hxy
      by_contra hne
      have hmem : x ∈ C.erase y := mem_erase.mpr ⟨hne,hHC hx⟩
      rw [← hxy] at hmem
      exact (mem_erase.mp hmem).1 rfl
  let P := D.filter (fun A => C \ A ⊆ H)
  let Q := D.filter (fun A => ¬ C \ A ⊆ H)
  have hP : P.card ≤ H.card.choose 2 := by
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun A => C \ A)
    · intro A hA
      obtain ⟨ha,hsub⟩ := mem_filter.mp hA
      obtain ⟨hac,ha4⟩ := hd A ha
      exact mem_powersetCard.mpr ⟨hsub,by rw [card_sdiff_of_subset hac,hc,ha4]⟩
    · intro A hA B hB he
      have := congrArg (fun X => C \ X) he
      rw [Finset.sdiff_sdiff_eq_self (hd A (mem_filter.mp hA).1).1,
        Finset.sdiff_sdiff_eq_self (hd B (mem_filter.mp hB).1).1] at this
      exact this
  have plow (A : Finset V) (ha : A ∈ Q) : ∃ x, x ∈ C \ A ∧ x ∉ H := by
    by_contra h
    apply (mem_filter.mp ha).2
    intro x hx
    by_contra hm
    exact h ⟨x,hx,hm⟩
  let f (A : Finset V) := if h : A ∈ Q then Classical.choose (plow A h)
    else Classical.choose (show C.Nonempty from card_pos.mp (by omega))
  have hf (A : Finset V) (ha : A ∈ Q) : f A ∈ C \ A ∧ f A ∉ H := by
    simpa only [f,dif_pos ha] using Classical.choose_spec (plow A ha)
  have hQ : Q.card ≤ (C \ H).card := by
    apply card_le_card_of_injOn f
    · intro A ha
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hf A ha).1).1,(hf A ha).2⟩
    · intro A ha B hb he
      by_contra hne
      have hx := (hf A ha).1
      have hy := (hf B hb).1
      rw [← he] at hy
      obtain ⟨hxc,hxa⟩ := mem_sdiff.mp hx
      obtain ⟨_,hxb⟩ := mem_sdiff.mp hy
      have haD := (mem_filter.mp ha).1
      have hbD := (mem_filter.mp hb).1
      have hsub : A ∪ B ⊆ C.erase (f A) := by
        intro x hx
        rcases mem_union.mp hx with h|h
        · exact mem_erase.mpr ⟨fun e => hxa (e ▸ h), (hd A haD).1 h⟩
        · exact mem_erase.mpr ⟨fun e => hxb (e ▸ h), (hd B hbD).1 h⟩
      have hmin : 5 ≤ (A ∪ B).card := by
        by_contra h
        have aa : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by have := (hd A haD).2; omega)
        have bb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by have := (hd B hbD).2; omega)
        exact hne (aa.trans bb.symm)
      have hcard : (C.erase (f A)).card = 5 := by rw [card_erase_of_mem hxc,hc]
      have hEq := eq_of_subset_of_card_le hsub (by omega)
      have hR := hu A haD B hbD (hEq.symm ▸ hcard)
      rw [hEq] at hR
      exact (hf A ha).2 (mem_filter.mpr ⟨hxc,hR⟩)
  rw [card_sdiff_of_subset hHC,hc] at hQ
  have hs := card_filter_add_card_filter_not (s := D) (fun A => C \ A ⊆ H)
  change P.card + Q.card = D.card at hs
  by_cases hj : H.card = 0
  · have hen : H = ∅ := card_eq_zero.mp hj
    have hdis : (↑D : Set (Finset V)).PairwiseDisjoint (fun A => C \ A) := by
      intro A ha B hb hne
      have haD : A ∈ D := mem_coe.mp ha
      have hbD : B ∈ D := mem_coe.mp hb
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨hxc,hxa⟩ := mem_sdiff.mp hx
      obtain ⟨_,hxb⟩ := mem_sdiff.mp hy
      have hs : A ∪ B ⊆ C.erase x := by
        intro z hz
        rcases mem_union.mp hz with h|h
        · exact mem_erase.mpr ⟨fun e => hxa (e ▸ h),(hd A haD).1 h⟩
        · exact mem_erase.mpr ⟨fun e => hxb (e ▸ h),(hd B hbD).1 h⟩
      have hmin : 5 ≤ (A ∪ B).card := by
        by_contra h
        have aa : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by have := (hd A haD).2; omega)
        have bb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by have := (hd B hbD).2; omega)
        exact hne (aa.trans bb.symm)
      have hC5 : (C.erase x).card = 5 := by rw [card_erase_of_mem hxc,hc]
      have he := eq_of_subset_of_card_le hs (by omega)
      have hR := hu A haD B hbD (he.symm ▸ hC5)
      rw [he] at hR
      have hxH : x ∈ H := mem_filter.mpr ⟨hxc,hR⟩
      simp [hen] at hxH
    have hsum : (D.biUnion (fun A => C \ A)).card = D.card * 2 := by
      rw [card_biUnion hdis]
      have hh : ∀ A ∈ D, (C \ A).card = 2 := fun A ha => by
        rw [card_sdiff_of_subset (hd A ha).1,hc,(hd A ha).2]
      simp [sum_congr rfl hh]
    have hle : (D.biUnion (fun A => C \ A)).card ≤ 6 := by
      rw [← hc]
      apply card_le_card
      intro x hx
      obtain ⟨A,_,hx⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp hx).1
    have ha : D.card ≤ 3 := by omega
    have arithmetic : ∀ r : Fin 6, 3 ≤ (if r.val = 0 then 3 else r.val.choose 2+(6-r.val)) := by decide
    exact ha.trans (arithmetic ⟨R.card,by omega⟩)
  · have arithmetic : ∀ (h r : Fin 6), 0 < h.val → h.val ≤ r.val →
        h.val.choose 2+(6-h.val) ≤ (if r.val = 0 then 3 else r.val.choose 2+(6-r.val)) := by decide
    have bound : D.card ≤ H.card.choose 2+(6-H.card) := by omega
    have hpos : 0 < H.card := Nat.pos_of_ne_zero hj
    exact bound.trans (arithmetic ⟨H.card,by omega⟩ ⟨R.card,by omega⟩ hpos hH)

/-- Four-uniform family with a unique available six-set. At most one five-set
can contain any four-set outside this six-set. -/
theorem fourFamily_one_six_rank_budget (D R : Finset (Finset V)) (U C : Finset V)
    (hu : U.card = 8) (hc : C.card = 6) (hr : R.card ≤ 5)
    (hd : ∀ A ∈ D, A.card = 4)
    (hR : ∀ B ∈ R, B.card = 5)
    (hRR : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → A ∪ B = U ∨ A ∪ B = C)
    (hDD : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → A ∪ B = U ∨ A ∪ B ∈ R ∨ A ∪ B = C) :
    D.card ≤ (if R.card = 0 then 3 else R.card.choose 2 + (6-R.card)) ∨
      (D.card ≤ 6 ∧ (R.card = 0 → D.card ≤ 2)) := by
  classical
  by_cases h_in : ∀ A ∈ D, A ⊆ C
  · have hsmall := fourFamily_inside_six_rank_budget D R C hc hr (fun A hA => ⟨h_in A hA,hd A hA⟩) (by
      intro A hA B hB hj
      have hne : A ≠ B := by rintro rfl; simp [hd A hA] at hj
      rcases hDD A hA B hB hne with h|h|h
      · rw [h,hu] at hj
        contradiction
      · exact h
      · rw [h,hc] at hj
        contradiction)
    exact Or.inl hsmall
  apply Or.inr
  push Not at h_in
  obtain ⟨A,ha,hna⟩ := h_in
  let E := R.filter (fun B => A ⊆ B)
  have he : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    obtain ⟨hxR,hAX⟩ := mem_filter.mp hx
    obtain ⟨hyR,hAY⟩ := mem_filter.mp hy
    by_contra hne
    rcases hRR X hxR Y hyR hne with h|h
    · have hAint := card_le_card (subset_inter hAX hAY)
      have hj := card_union_add_card_inter X Y
      rw [h,hu,hR X hxR,hR Y hyR] at hj
      rw [hd A ha] at hAint
      omega
    · exact hna (h ▸ hAX.trans subset_union_left)
  let B := if he' : E.Nonempty then Classical.choose he' else ∅
  have hB5 : B.card ≤ 5 := by
    dsimp only [B]
    split
    next hp => rw [hR _ (mem_filter.mp (Classical.choose_spec hp)).1]
    next => simp
  have bes (X : Finset V) (hx : X ∈ E) : X = B := by
    have hn : E.Nonempty := ⟨X,hx⟩
    rw [show B = Classical.choose hn by simp [B,hn]]
    exact card_le_one.mp he _ hx _ (Classical.choose_spec hn)
  let P := (B.powersetCard 4).erase A
  have hP : P.card ≤ 4 := by
    by_cases hn : E.Nonempty
    · have hin : A ∈ B.powersetCard 4 := by
        have heq : B = Classical.choose hn := by simp [B,hn]
        rw [heq]
        exact mem_powersetCard.mpr ⟨(mem_filter.mp (Classical.choose_spec hn)).2,hd A ha⟩
      have hl : (B.powersetCard 4).card ≤ 5 := by
        rw [card_powersetCard]
        exact (Nat.choose_le_choose 4 hB5).trans (by decide)
      rw [show P = (B.powersetCard 4).erase A by rfl,card_erase_of_mem hin]
      omega
    · have hb : B = ∅ := by simp [B,hn]
      dsimp only [P]
      rw [hb]
      have hv : ((∅ : Finset V).powersetCard 4).card = 0 := by simp [card_powersetCard]
      exact card_erase_le.trans (by omega)
  have cov : D ⊆ insert A (insert (U \ A) P) := by
    intro X hx
    by_cases hAX : A = X
    · exact mem_insert.mpr (Or.inl hAX.symm)
    · rcases hDD A ha X hx hAX with h|h|h
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl
          (fullPartner U A X hu (hd A ha) (hd X hx) h))))
      · have hj := bes _ (mem_filter.mpr ⟨h,subset_union_left⟩)
        exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
          (mem_erase.mpr ⟨fun e => hAX e.symm,mem_powersetCard.mpr ⟨hj ▸ subset_union_right,hd X hx⟩⟩))))
      · exact (hna (h ▸ subset_union_left)).elim
  have hp := card_le_card cov
  have h2 := card_insert_le (s := P) (U \ A)
  have h1 := card_insert_le (s := insert (U \ A) P) A
  refine ⟨by omega,?_⟩
  intro hr0
  have hR0 := card_eq_zero.mp hr0
  have he0 : ¬ E.Nonempty := by simp [E,hR0]
  have hb : B = ∅ := by simp [B,he0]
  have hv : ((∅ : Finset V).powersetCard 4).card = 0 := by simp [card_powersetCard]
  have hp0 : P.card = 0 := by
    dsimp only [P]
    rw [hb]
    have h : (((∅ : Finset V).powersetCard 4).erase A).card ≤ ((∅ : Finset V).powersetCard 4).card := card_erase_le
    omega
  omega

#print axioms fourFamily_inside_six_rank_budget
#print axioms fourFamily_one_six_rank_budget

end UnionClosedBoundary
