import CardinalitySevenNineTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A common five-element container makes every nonempty proper member
nonnegative after averaging over those five elements, not all eight. -/
theorem cardinalityWeighted_seven_of_five_container (F : Finset (Finset V)) (U C : Finset V)
    (htop : U ∈ F) (hU : U.card = 7) (hC : C.card = 5) (hCU : C ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hc : ∀ A ∈ F, A ≠ U → A ⊆ C) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) := ∑ k ∈ C, contribution k A
  let f (A : Finset V) : ℤ := (if A = U then 35 else 0) + (if A.card = 0 then -5 else 0)
  have hEach (A : Finset V) (hA : A ∈ F) : f A ≤ w A := by
    by_cases hAU : A = U
    · subst A
      have htopw : w U = 35 := by
        dsimp only [w]
        have hconst (k : V) (hk : k ∈ C) : contribution k U = 7 := by
          simp [contribution,hU,hCU hk]
        rw [sum_congr rfl hconst]
        simp [hC]
      have hn : U ≠ ∅ := (card_pos.mp (by omega)).ne_empty
      simp [f,hn,htopw]
    · have hsub := hc A hA hAU
      have hle : A.card ≤ 5 := hC ▸ card_le_card hsub
      have cases : A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by
        by_cases hn : A.Nonempty
        · have := hshort A hA hn
          omega
        · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
      dsimp [f,w]
      rw [sum_contribution C A hsub,hC]
      simp only [hAU,if_false,zero_add]
      rcases cases with e|e|e|e <;> rw [e] <;> decide
  let Z := F.filter (fun A => A.card = 0)
  have hZ : Z.card ≤ 1 := card_le_one.mpr (fun A hA B hB =>
    (card_eq_zero.mp (mem_filter.mp hA).2).trans (card_eq_zero.mp (mem_filter.mp hB).2).symm)
  have top : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have hpos : 0 ≤ ∑ A ∈ F, f A := by
    simp only [f,sum_add_distrib,← sum_filter,top,sum_const,nsmul_eq_mul]
    change 0 ≤ (1 : ℤ) * 35 + (Z.card : ℤ) * (-5)
    omega
  have total : 0 ≤ ∑ k ∈ C, score F k := by
    simp only [score,sum_comm (s := C) (t := F)]
    exact hpos.trans (sum_le_sum hEach)
  by_contra hn
  exact (not_lt_of_ge total) (sum_neg
    (fun k _ => lt_of_not_ge (fun hk => hn ⟨k,(score_nonneg_iff F k).1 hk⟩))
    (card_pos.mp (by omega)))

/-- If size six is absent, the two missing elements of any five-set
occur together in every member of a seven-element family. -/
theorem five_missing_pair (F : Finset (Finset V)) (U C : Finset V)
    (hU : U.card = 7) (hC : C.card = 5) (hcF : C ∈ F)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h6 : ∀ A ∈ F, A.card ≠ 6)
    (A : Finset V) (hA : A ∈ F) : A ⊆ C ∨ U \ C ⊆ A := by
  classical
  by_cases hra : A ⊆ C
  · exact Or.inl hra
  right
  have hf := hu C hcF A hA
  have hsub' := hsub _ hf
  have hle := card_le_card hsub'
  have hgt : 5 < (C ∪ A).card := by
    by_contra h
    have ee : C = C ∪ A := eq_of_subset_of_card_le subset_union_left (by omega)
    exact hra (ee.symm ▸ subset_union_right)
  have hn := h6 _ hf
  have eq : C ∪ A = U := eq_of_subset_of_card_le hsub' (by omega)
  intro x hx
  obtain ⟨hxU,hxC⟩ := mem_sdiff.mp hx
  rw [← eq] at hxU
  exact (mem_union.mp hxU).resolve_left hxC

/-- No order-six member: on seven points, the five-sets' missing pairs
are linked and greatly restrict the possible triples. -/
theorem cardinalityWeighted_seven_no_six
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h6 : ∀ A ∈ F, A.card ≠ 6) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  by_cases ht9 : T.card ≤ 9
  · exact cardinalityWeighted_seven_at_most_nine_triples F U htop hU hsub hu hshort ht9
  have tf (A : Finset V) (ha : A ∈ T) : A ∈ F ∧ A.card = 3 := mem_filter.mp ha
  obtain ⟨Y,hY⟩ := card_pos.mp (show 0 < T.card by omega)
  have htp : 0 < (T.erase Y).card := by rw [card_erase_of_mem hY]; omega
  obtain ⟨Z,hZx⟩ := card_pos.mp htp
  obtain ⟨hneZ,hZ⟩ := mem_erase.mp hZx
  by_cases hex5 : ∃ C ∈ F, C.card = 5
  swap
  · exfalso
    let C := Y ∪ Z
    have hc : C ∈ F := hu Y (tf Y hY).1 Z (tf Z hZ).1
    have hc4 : C.card = 4 := by
      have hb := card_union_add_card_inter Y Z
      have hY3 := (tf Y hY).2
      have hZ3 := (tf Z hZ).2
      have hg := card_union_gt_of_same_card Y Z (hY3.trans hZ3.symm) hneZ.symm
      have hn5 : C.card ≠ 5 := fun h => hex5 ⟨C,hc,h⟩
      have hn6 := h6 C hc
      change C.card + _ = _ at hb
      change Y.card < C.card at hg
      omega
    have sub (A : Finset V) (ha : A ∈ T) : A ⊆ C ∨ A = U \ C := by
      have hf := hu A (tf A ha).1 C hc
      have huc := card_le_card (hsub _ hf)
      have hmin := card_le_card (subset_union_right (s₁ := A) (s₂ := C))
      have h3 := (tf A ha).2
      have no5 : (A ∪ C).card ≠ 5 := fun h => hex5 ⟨_,hf,h⟩
      have no6 := h6 _ hf
      by_cases he : (A ∪ C).card = 4
      · exact Or.inl ((eq_of_subset_of_card_le subset_union_right (by omega) :
          C = A ∪ C).symm ▸ subset_union_left)
      · have htop' := eq_of_subset_of_card_le (hsub _ hf) (by omega)
        have hi := card_union_add_card_inter A C
        rw [htop',hU,h3,hc4] at hi
        have hnil : A ∩ C = ∅ := card_eq_zero.mp (by omega)
        right
        apply eq_of_subset_of_card_le
        · intro x hx
          refine mem_sdiff.mpr ⟨hsub A (tf A ha).1 hx,fun hxc => ?_⟩
          have h : x ∈ A ∩ C := mem_inter.mpr ⟨hx,hxc⟩
          simp [hnil] at h
        · rw [card_sdiff_of_subset (hsub C hc),hU,hc4,h3]
    have hs : T ⊆ insert (U \ C) (C.powersetCard 3) := by
      intro A ha
      rcases sub A ha with h|h
      · exact mem_insert.mpr (Or.inr (mem_powersetCard.mpr ⟨h,(tf A ha).2⟩))
      · exact mem_insert.mpr (Or.inl h)
    have hT := card_le_card hs
    have hm := card_insert_le (s := C.powersetCard 3) (U \ C)
    have hh : (C.powersetCard 3).card = 4 := by rw [card_powersetCard,hc4]; decide
    omega
  obtain ⟨C,hc,hc5⟩ := hex5
  have cU := hsub C hc
  by_cases hother : ∃ D ∈ F, D.card = 5 ∧ C ≠ D
  · exfalso
    obtain ⟨D,hd,hd5,hcd⟩ := hother
    let P := U \ C
    let Q := U \ D
    have p2 : P.card = 2 := by rw [card_sdiff_of_subset cU,hU,hc5]
    have q2 : Q.card = 2 := by rw [card_sdiff_of_subset (hsub D hd),hU,hd5]
    have hCD : C ∪ D = U := by
      have hF := hu C hc D hd
      have hle := card_le_card (hsub _ hF)
      have hgt := card_union_gt_of_same_card C D (hc5.trans hd5.symm) hcd
      have hn := h6 _ hF
      exact eq_of_subset_of_card_le (hsub _ hF) (by omega)
    have hpD : P ⊆ D := by
      intro x hx
      obtain ⟨hxu,hxc⟩ := mem_sdiff.mp hx
      rw [← hCD] at hxu
      exact (mem_union.mp hxu).resolve_left hxc
    have pq : Disjoint P Q := disjoint_left.mpr (fun x hx hq => (mem_sdiff.mp hq).2 (hpD hx))
    have pq4 : (P ∪ Q).card = 4 := by rw [card_union_of_disjoint pq,p2,q2]
    have hj : (C ∩ D).card = 3 := by
      have z := card_union_add_card_inter C D
      rw [hCD,hU,hc5,hd5] at z
      omega
    let I := T.filter (fun A => A ⊆ C ∧ A ⊆ D)
    let L := T.filter (fun A => ¬ A ⊆ C)
    let R := T.filter (fun A => ¬ A ⊆ D)
    have cap (B E Pb Qb : Finset V) (hb : B ∈ F) (he : E ∈ F)
        (hb5 : B.card = 5) (he5 : E.card = 5)
        (pb : Pb = U \ B) (qb : Qb = U \ E)
        (pb2 : Pb.card = 2) (hu4 : (Pb ∪ Qb).card = 4) (j : (B ∩ E).card = 3) :
        (T.filter (fun A => ¬ A ⊆ B)).card ≤ 3 := by
      calc
        _ ≤ ((B ∩ E).powersetCard 1).card := by
          apply card_le_card_of_injOn (fun A => A \ Pb)
          · intro A ha
            obtain ⟨haT,haB⟩ := mem_filter.mp ha
            obtain ⟨haF,ha3⟩ := tf A haT
            have pbA : Pb ⊆ A := pb.symm ▸
              (five_missing_pair F U B hU hb5 hb hsub hu h6 A haF).resolve_left haB
            have ae : A ⊆ E := (five_missing_pair F U E hU he5 he hsub hu h6 A haF).resolve_right (fun h => by
              have hh : (Pb ∪ Qb).card ≤ A.card := card_le_card (union_subset pbA (qb.symm ▸ h))
              omega)
            exact mem_powersetCard.mpr ⟨fun x hx => by
              obtain ⟨hxa,hnot⟩ := mem_sdiff.mp hx
              refine mem_inter.mpr ⟨?_,ae hxa⟩
              by_contra hn
              exact hnot (pb.symm ▸ mem_sdiff.mpr ⟨hsub A haF hxa,hn⟩),by
              rw [card_sdiff_of_subset pbA,ha3,pb2]⟩
          · intro A ha X hx eq
            have pbA : Pb ⊆ A := pb.symm ▸ (five_missing_pair F U B hU hb5 hb hsub hu h6 A
              (tf A (mem_filter.mp ha).1).1).resolve_left (mem_filter.mp ha).2
            have pbX : Pb ⊆ X := pb.symm ▸ (five_missing_pair F U B hU hb5 hb hsub hu h6 X
              (tf X (mem_filter.mp hx).1).1).resolve_left (mem_filter.mp hx).2
            have e := congrArg (fun S => S ∪ Pb) eq
            change (A \ Pb) ∪ Pb = (X \ Pb) ∪ Pb at e
            rw [sdiff_union_of_subset pbA,sdiff_union_of_subset pbX] at e
            exact e
        _ = 3 := by rw [card_powersetCard,j]; decide
    have hL : L.card ≤ 3 := cap C D P Q hc hd hc5 hd5 rfl rfl p2 pq4 hj
    have hR : R.card ≤ 3 := cap D C Q P hd hc hd5 hc5 rfl rfl q2
      (by rw [union_comm,pq4]) (by rwa [inter_comm])
    have hI : I.card ≤ 1 := by
      calc
        I.card ≤ ((C ∩ D).powersetCard 3).card := card_le_card (fun A ha => by
          obtain ⟨haT,hac,had⟩ := mem_filter.mp ha
          exact mem_powersetCard.mpr ⟨subset_inter hac had,(tf A haT).2⟩)
        _ = 1 := by rw [card_powersetCard,hj]; decide
    have hcov : T ⊆ L ∪ R ∪ I := by
      intro A ha
      by_cases hx : A ⊆ C <;> by_cases hy : A ⊆ D <;> simp [L,R,I,ha,hx,hy]
    have hT := card_le_card hcov
    have a := card_union_le L R
    have b := card_union_le (L ∪ R) I
    omega
  have unique5 (A : Finset V) (ha : A ∈ F) (h5 : A.card = 5) : A = C := by
    by_contra hn
    exact hother ⟨A,ha,h5,Ne.symm hn⟩
  let P := U \ C
  have hp2 : P.card = 2 := by rw [card_sdiff_of_subset cU,hU,hc5]
  have ext (A : Finset V) (ha : A ∈ F) (hout : ¬ A ⊆ C) : P ⊆ A :=
    (five_missing_pair F U C hU hc5 hc hsub hu h6 A ha).resolve_left hout
  have extRanks (A : Finset V) (ha : A ∈ F) (hout : ¬ A ⊆ C) :
      A.card = 3 ∨ A.card = 4 ∨ A = U := by
    have hcA := card_le_card (hsub A ha)
    have hn := h6 A ha
    have hn5 : A.card ≠ 5 := fun h => hout (unique5 A ha h ▸ Subset.rfl)
    have hne : A.Nonempty := by
      by_contra h
      exact hout (not_nonempty_iff_eq_empty.mp h ▸ empty_subset _)
    have h3 := hshort A ha hne
    by_cases h8 : A.card = 7
    · exact Or.inr (Or.inr (eq_of_subset_of_card_le (hsub A ha) (by omega)))
    · omega
  by_cases all : ∀ A ∈ F, A ≠ U → A ⊆ C
  · exact cardinalityWeighted_seven_of_five_container F U C htop hU hc5 cU hshort all
  exfalso
  have outside : ∃ A ∈ F, A ≠ U ∧ ¬ A ⊆ C := by
    by_contra h
    exact all (fun A ha hAU => by
      by_contra hh
      exact h ⟨A,ha,hAU,hh⟩)
  obtain ⟨B,hb,hbU,hbC⟩ := outside
  let T0 := T.filter (fun A => A ⊆ C)
  let T1 := T.filter (fun A => ¬ A ⊆ C)
  have hT0 : T0.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA X hX
    have inside (A : Finset V) (hA : A ∈ T0) : A = U \ B := by
      obtain ⟨haT,haC⟩ := mem_filter.mp hA
      obtain ⟨haF,ha3⟩ := tf A haT
      have hd : Disjoint A P := disjoint_left.mpr (fun x hx hP => (mem_sdiff.mp hP).2 (haC hx))
      have h5 : (A ∪ P).card = 5 := by rw [card_union_of_disjoint hd,ha3,hp2]
      have hmin := card_le_card (show A ∪ P ⊆ A ∪ B from
        union_subset subset_union_left ((ext B hb hbC).trans subset_union_right))
      have hF := hu A haF B hb
      have hnC : ¬ A ∪ B ⊆ C := fun h => hbC (subset_union_right.trans h)
      have hU' : A ∪ B = U := by
        rcases extRanks (A ∪ B) hF hnC with h|h|h <;> omega
      have b4 : B.card ≤ 4 := by
        rcases extRanks B hb hbC with h|h|h
        · omega
        · omega
        · exact (hbU h).elim
      have jj := card_union_add_card_inter A B
      rw [hU',hU,ha3] at jj
      have hnil : A ∩ B = ∅ := card_eq_zero.mp (by omega)
      apply eq_of_subset_of_card_le
      · intro x hx
        refine mem_sdiff.mpr ⟨hsub A haF hx,fun hxB => ?_⟩
        have h : x ∈ A ∩ B := mem_inter.mpr ⟨hx,hxB⟩
        simp [hnil] at h
      · rw [card_sdiff_of_subset (hsub B hb),hU,ha3]
        omega
    exact (inside A hA).trans (inside X hX).symm
  let E4 := F.filter (fun A => A.card = 4 ∧ ¬ A ⊆ C)
  have e4 : E4.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA X hX
    obtain ⟨ha,ha4,haC⟩ := mem_filter.mp hA
    obtain ⟨hx,hx4,hxC⟩ := mem_filter.mp hX
    by_contra hneq
    have hJ := card_union_add_card_inter A X
    have hmin := card_union_gt_of_same_card A X (ha4.trans hx4.symm) hneq
    have hP := card_le_card (subset_inter (ext A ha haC) (ext X hx hxC))
    rw [hp2] at hP
    have hnC : ¬ A ∪ X ⊆ C := fun h => haC (subset_union_left.trans h)
    rcases extRanks (A ∪ X) (hu A ha X hx) hnC with h|h|h
    · omega
    · omega
    · rw [h,hU] at hJ
      omega
  have e3 : T1.card ≤ 2 := by
    by_contra hn
    obtain ⟨A,hA⟩ := card_pos.mp (show 0 < T1.card by omega)
    obtain ⟨haT,haC⟩ := mem_filter.mp hA
    obtain ⟨ha,ha3⟩ := tf A haT
    have map (X : Finset V) (hx : X ∈ T1.erase A) :
        A ∪ X ∈ E4 ∧ X = P ∪ ((A ∪ X) \ A) := by
      obtain ⟨hne,hX⟩ := mem_erase.mp hx
      obtain ⟨hxT,hxC⟩ := mem_filter.mp hX
      obtain ⟨hx,hx3⟩ := tf X hxT
      have hp := card_le_card (subset_inter (ext A ha haC) (ext X hx hxC))
      rw [hp2] at hp
      have hgt := card_union_gt_of_same_card A X (ha3.trans hx3.symm) hne.symm
      have hj := card_union_add_card_inter A X
      have heP : P = A ∩ X :=
        eq_of_subset_of_card_le (subset_inter (ext A ha haC) (ext X hx hxC)) (by omega)
      refine ⟨mem_filter.mpr ⟨hu A ha X hx,by omega,fun h => haC (subset_union_left.trans h)⟩,?_⟩
      ext x
      rw [heP]
      simp only [mem_union,mem_sdiff,mem_inter]
      tauto
    have hh : (T1.erase A).card ≤ E4.card := by
      apply card_le_card_of_injOn (fun X => A ∪ X)
      · exact fun X hx => (map X hx).1
      · intro X hx Y hy h
        change A ∪ X = A ∪ Y at h
        exact (map X hx).2.trans (h.symm ▸ (map Y hy).2.symm)
    rw [card_erase_of_mem hA] at hh
    omega
  have split := card_filter_add_card_filter_not (s := T) (fun A => A ⊆ C)
  change T0.card + T1.card = T.card at split
  omega

#print axioms cardinalityWeighted_seven_no_six
end UnionClosedBoundary
