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

/-- If all four-sets fit in a six-set and only three five-sets can occur as
their unions, there are at most six four-sets. Complement edges at any
point outside the designated high-degree set are unique. -/
theorem fourFamily_inside_six (D R : Finset (Finset V)) (C : Finset V)
    (hc : C.card = 6) (hr : R.card ≤ 3)
    (hd : ∀ A ∈ D, A ⊆ C ∧ A.card = 4)
    (hu : ∀ A ∈ D, ∀ B ∈ D, (A ∪ B).card = 5 → A ∪ B ∈ R) : D.card ≤ 6 := by
  classical
  let H := C.filter (fun x => C.erase x ∈ R)
  have hHC : H ⊆ C := filter_subset _ _
  have hH : H.card ≤ 3 := by
    refine le_trans (card_le_card_of_injOn (fun x => C.erase x) ?_ ?_) hr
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
  have hnum : H.card.choose 2 + (6 - H.card) ≤ 6 := by
    rcases (show H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 by omega) with e|e|e|e <;> rw [e] <;> decide
  omega

/-- Four-uniform family with a unique available six-set. At most one five-set
can contain any four-set outside this six-set. -/
theorem fourFamily_one_six_three_fives (D R : Finset (Finset V)) (U C : Finset V)
    (hu : U.card = 8) (hc : C.card = 6) (hr : R.card ≤ 3)
    (hd : ∀ A ∈ D, A.card = 4)
    (hR : ∀ B ∈ R, B.card = 5)
    (hRR : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → A ∪ B = U ∨ A ∪ B = C)
    (hDD : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → A ∪ B = U ∨ A ∪ B ∈ R ∨ A ∪ B = C) :
    D.card ≤ 7 := by
  classical
  by_cases h_in : ∀ A ∈ D, A ⊆ C
  · have hsmall := fourFamily_inside_six D R C hc hr (fun A hA => ⟨h_in A hA,hd A hA⟩) (by
      intro A hA B hB hj
      have hne : A ≠ B := by rintro rfl; simp [hd A hA] at hj
      rcases hDD A hA B hB hne with h|h|h
      · rw [h,hu] at hj
        contradiction
      · exact h
      · rw [h,hc] at hj
        contradiction)
    omega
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
  let P := B.powersetCard 4
  have hP : P.card ≤ 5 := by
    rw [card_powersetCard]
    exact (Nat.choose_le_choose 4 hB5).trans (by decide)
  have cov : D ⊆ insert A (insert (U \ A) P) := by
    intro X hx
    by_cases hAX : A = X
    · exact mem_insert.mpr (Or.inl hAX.symm)
    · rcases hDD A ha X hx hAX with h|h|h
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl
          (fullPartner U A X hu (hd A ha) (hd X hx) h))))
      · have hj := bes _ (mem_filter.mpr ⟨h,subset_union_left⟩)
        exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
          (mem_powersetCard.mpr ⟨hj ▸ subset_union_right,hd X hx⟩))))
      · exact (hna (h ▸ subset_union_left)).elim
  have hp := card_le_card cov
  have h2 := card_insert_le (s := P) (U \ A)
  have h1 := card_insert_le (s := insert (U \ A) P) A
  omega

/-- Five-sets with pairwise union an eight-set have disjoint three-element
complements, so there can be only two. -/
theorem fiveFamily_full_pairs (R : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8) (hR : ∀ A ∈ R, A ⊆ U ∧ A.card = 5)
    (h : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → A ∪ B = U) : R.card ≤ 2 := by
  classical
  have hd : (↑R : Set (Finset V)).PairwiseDisjoint (fun A => U \ A) := by
    intro A ha B hb hne
    have hh := h A (mem_coe.mp ha) B (mem_coe.mp hb) hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hxU,hxA⟩ := mem_sdiff.mp hx
    rw [← hh] at hxU
    exact (mem_union.mp hxU).elim hxA (mem_sdiff.mp hy).2
  have hsum : (R.biUnion (fun A => U \ A)).card = R.card * 3 := by
    rw [card_biUnion hd]
    have hh : ∀ A ∈ R, (U \ A).card = 3 := fun A ha => by
      rw [card_sdiff_of_subset (hR A ha).1,hU,(hR A ha).2]
    simp [sum_congr rfl hh]
  have hle : (R.biUnion (fun A => U \ A)).card ≤ U.card := by
    apply card_le_card
    intro x hx
    obtain ⟨A,_,hx⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp hx).1
  omega

/-- Two six-sets with whole-universe union and at most one possible
five-union cannot support more than seven distinct four-sets. -/
theorem fourFamily_two_sixes_one_five (D R : Finset (Finset V)) (U C E : Finset V)
    (hU : U.card = 8) (hC : C.card = 6) (hE : E.card = 6)
    (hCE : C ∪ E = U) (hR1 : R.card ≤ 1)
    (hd : ∀ A ∈ D, A.card = 4)
    (hR : ∀ A ∈ R, A.card = 5)
    (hun : ∀ A ∈ D, ∀ B ∈ D, A ≠ B →
      A ∪ B = U ∨ A ∪ B ∈ R ∨ A ∪ B = C ∨ A ∪ B = E) : D.card ≤ 7 := by
  classical
  let B := if h : R.Nonempty then Classical.choose h else ∅
  have hB5 : B.card ≤ 5 := by
    dsimp only [B]
    split
    next h => rw [hR _ (Classical.choose_spec h)]
    next => simp
  have rEq (X : Finset V) (hx : X ∈ R) : X = B := by
    have hn : R.Nonempty := ⟨X,hx⟩
    rw [show B = Classical.choose hn by simp [B,hn]]
    exact card_le_one.mp hR1 _ hx _ (Classical.choose_spec hn)
  by_contra hn
  have cov (A : Finset V) (ha : A ∈ D) : A ⊆ C ∨ A ⊆ E := by
    by_contra hno
    let P := B.powersetCard 4
    have hP : P.card ≤ 5 := by
      rw [card_powersetCard]
      exact (Nat.choose_le_choose 4 hB5).trans (by decide)
    have hcov : D ⊆ insert A (insert (U \ A) P) := by
      intro X hx
      by_cases hAX : A = X
      · exact mem_insert.mpr (Or.inl hAX.symm)
      · rcases hun A ha X hx hAX with h|h|h|h
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl
            (fullPartner U A X hU (hd A ha) (hd X hx) h))))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
            (mem_powersetCard.mpr ⟨rEq _ h ▸ subset_union_right,hd X hx⟩))))
        · exact (hno (Or.inl (h ▸ subset_union_left))).elim
        · exact (hno (Or.inr (h ▸ subset_union_left))).elim
    have hp := card_le_card hcov
    have h2 := card_insert_le (s := P) (U \ A)
    have h1 := card_insert_le (s := insert (U \ A) P) A
    omega
  have route (K : Finset V) (hK : K.card = 6) (I : Finset V) (hI : I.card = 6)
      (ho : ∀ X ∈ D, X ⊆ K ∨ X ⊆ I) :
      (∀ A ∈ D, ∀ X ∈ D, A ≠ X → A ∪ X = U ∨ A ∪ X ∈ R ∨ A ∪ X = K ∨ A ∪ X = I) →
      (∃ A ∈ D, A ⊆ K ∧ ¬ A ⊆ I) →
      (D.filter (fun X => ¬ X ⊆ K)).card ≤ 2 := by
    rintro hpair ⟨A,ha,haK,haI⟩
    let P := D.filter (fun X => ¬ X ⊆ K)
    let J := P.filter (fun X => A ∪ X ∈ R)
    have hJ : J.card ≤ 1 := by
      apply card_le_one.mpr
      intro X hx Y hy
      have hxP := (mem_filter.mp hx).1
      have hyP := (mem_filter.mp hy).1
      have hxD := (mem_filter.mp hxP).1
      have hyD := (mem_filter.mp hyP).1
      have xI := (ho X hxD).resolve_left ((mem_filter.mp hxP).2)
      have yI := (ho Y hyD).resolve_left ((mem_filter.mp hyP).2)
      have hRX := (mem_filter.mp hx).2
      have hRY := (mem_filter.mp hy).2
      have ee := (rEq _ hRX).trans (rEq _ hRY).symm
      have intle : ((A ∪ X) ∩ I).card ≤ 4 := by
        obtain ⟨a,haA,hna⟩ : ∃ a ∈ A, a ∉ I := by
          by_contra h
          apply haI
          intro a hA
          by_contra hi
          exact h ⟨a,hA,hi⟩
        have hl : (A ∪ X) ∩ I ⊆ (A ∪ X).erase a := by
          intro x hx
          obtain ⟨hx',hxi⟩ := mem_inter.mp hx
          exact mem_erase.mpr ⟨fun e => hna (e ▸ hxi),hx'⟩
        have hll := card_le_card hl
        rw [card_erase_of_mem (mem_union_left X haA),hR _ hRX] at hll
        exact hll
      have xeq : X = (A ∪ X) ∩ I :=
        eq_of_subset_of_card_le (subset_inter subset_union_right xI) (by rwa [hd X hxD])
      have yeq : Y = (A ∪ X) ∩ I :=
        eq_of_subset_of_card_le (subset_inter (ee.symm ▸ subset_union_right) yI) (by rwa [hd Y hyD])
      exact xeq.trans yeq.symm
    have hcov : P ⊆ insert (U \ A) J := by
      intro X hx
      obtain ⟨hxD,hxK⟩ := mem_filter.mp hx
      have neAX : A ≠ X := fun e => hxK (e ▸ haK)
      rcases hpair A ha X hxD neAX with h|h|h|h
      · exact mem_insert.mpr (Or.inl (fullPartner U A X hU (hd A ha) (hd X hxD) h))
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hx,h⟩))
      · exact (hxK (h ▸ subset_union_right)).elim
      · exact (haI (h ▸ subset_union_left)).elim
    have hl := card_le_card hcov
    change P.card ≤ 2
    have hi := card_insert_le (s := J) (U \ A)
    omega
  by_cases left : ∃ A ∈ D, A ⊆ C ∧ ¬ A ⊆ E
  · by_cases right : ∃ A ∈ D, A ⊆ E ∧ ¬ A ⊆ C
    · let L := D.filter (fun X => ¬ X ⊆ E)
      let W := D.filter (fun X => ¬ X ⊆ C)
      let M := D.filter (fun X => X ⊆ C ∧ X ⊆ E)
      have hw : W.card ≤ 2 := route C hC E hE cov hun left
      have hl : L.card ≤ 2 := route E hE C hC
        (fun X hx => (cov X hx).symm) (fun A ha X hx hne =>
          (hun A ha X hx hne).imp_right (fun hh => hh.imp_right Or.symm)) right
      have hI : (C ∩ E).card = 4 := by
        have := card_union_add_card_inter C E
        rw [hCE,hU,hC,hE] at this
        omega
      have hm : M.card ≤ 1 := by
        apply card_le_one.mpr
        intro X hx Y hy
        obtain ⟨hxD,hxc,hxe⟩ := mem_filter.mp hx
        obtain ⟨hyD,hyc,hye⟩ := mem_filter.mp hy
        have ex := eq_of_subset_of_card_le (subset_inter hxc hxe) (by rw [hI,hd X hxD])
        have ey := eq_of_subset_of_card_le (subset_inter hyc hye) (by rw [hI,hd Y hyD])
        exact ex.trans ey.symm
      have hsub : D ⊆ L ∪ W ∪ M := by
        intro X hx
        by_cases hxc : X ⊆ C <;> by_cases hxe : X ⊆ E <;>
          simp [L,W,M,hx,hxc,hxe]
      have hb := card_le_card hsub
      have hwm := card_union_le (L ∪ W) M
      have hlw := card_union_le L W
      omega
    · have ha : ∀ X ∈ D, X ⊆ C := fun X hx => by
        by_contra h
        exact right ⟨X,hx,(cov X hx).resolve_left h,h⟩
      have hf := fourFamily_inside_six D R C hC (by omega) (fun X hx => ⟨ha X hx,hd X hx⟩) (by
        intro X hx Y hy h5
        have hne : X ≠ Y := by rintro rfl; simp [hd X hx] at h5
        rcases hun X hx Y hy hne with h|h|h|h
        · rw [h,hU] at h5; contradiction
        · exact h
        · rw [h,hC] at h5; contradiction
        · rw [h,hE] at h5; contradiction)
      omega
  · have ha : ∀ X ∈ D, X ⊆ E := fun X hx => by
      by_contra h
      exact left ⟨X,hx,(cov X hx).resolve_right h,h⟩
    have hf := fourFamily_inside_six D R E hE (by omega) (fun X hx => ⟨ha X hx,hd X hx⟩) (by
      intro X hx Y hy h5
      have hne : X ≠ Y := by rintro rfl; simp [hd X hx] at h5
      rcases hun X hx Y hy hne with h|h|h|h
      · rw [h,hU] at h5; contradiction
      · exact h
      · rw [h,hC] at h5; contradiction
      · rw [h,hE] at h5; contradiction)
    omega

#print axioms fourFamily_inside_six
#print axioms fourFamily_one_six_three_fives
#print axioms fiveFamily_full_pairs
#print axioms fourFamily_two_sixes_one_five

end UnionClosedBoundary
