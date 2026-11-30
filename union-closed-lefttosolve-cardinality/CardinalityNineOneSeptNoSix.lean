import CardinalityNineOneSeptNoSixTables
import CardinalityNineSexticPairGeometry
import CardinalityNineNoFive

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 9000 in
/-- Multiple octics, exactly one seven-set, and no sextic on nine points.
A chosen five-set is normalized within the four cells cut out by the
seven-set and the set of octic omissions, so only its four cell sizes
need to be checked. -/
theorem cardinalityWeighted_nine_multiple_octics_one_seven_no_six
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (hD : D ∈ F) (d7 : D.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h6 : ∀ A ∈ F, A.card ≠ 6) (one : ∀ A ∈ F, A.card = 7 → A = D)
    (hOc : 2 ≤ (F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  by_cases hP : ∃ P ∈ F, P.card = 5
  swap
  · exact cardinalityWeighted_nine_two_octics_no_five F U htop hU hsub hu hmin
      (fun A hA r => hP ⟨A,hA,r⟩) hOc
  obtain ⟨P,hP,p5⟩ := hP
  let X := U.filter (fun k => U.erase k ∈ F)
  let O := U \ D
  let p := (D ∩ X).card
  let j := (O ∩ X).card
  let a := ((D ∩ X) ∩ P).card
  let b := ((D \ X) ∩ P).card
  let c := ((O ∩ X) ∩ P).card
  let d := ((O \ X) ∩ P).card
  have du := hsub _ hD
  have xu : X ⊆ U := filter_subset _ _
  have ou : O ⊆ U := sdiff_subset
  have o2 : O.card = 2 := by rw [card_sdiff_of_subset du,hU,d7]
  have p7 : p ≤ 7 := (card_le_card inter_subset_left).trans_eq d7
  have j2 : j ≤ 2 := (card_le_card inter_subset_left).trans_eq o2
  have hcount : 2 ≤ p+j := by
    have X2 : 2 ≤ X.card := (marked_octic_card F U hU hsub).symm ▸ hOc
    have eq : (D ∩ X) ∪ (O ∩ X) = X := by
      ext z
      simp only [mem_union,mem_inter,O,mem_sdiff]
      constructor
      · rintro (p|p) <;> exact p.2
      · intro h
        by_cases t : z ∈ D
        · exact Or.inl ⟨t,h⟩
        · exact Or.inr ⟨⟨xu h,t⟩,h⟩
    have dis : Disjoint (D ∩ X) (O ∩ X) := Finset.disjoint_left.mpr
      (fun _ h k => (mem_sdiff.mp (mem_inter.mp k).1).2 (mem_inter.mp h).1)
    have s := card_union_of_disjoint dis
    rw [eq] at s
    exact s ▸ X2
  obtain ⟨f,lim,rank,surj,join,inj,inter,eD,eX,eP⟩ :=
    encode_nine_rank_and_marker_anchor U D X P hU du xu (hsub _ hP)
  have dcode : f D = 127 := by rw [eD,d7]; rfl
  have xcode : f X = rankMarkerMask 7 p j := by rwa [d7] at eX
  have pcode : f P = rankAnchorMask 7 p j a b c d := by rwa [d7] at eP
  have tcode : f U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have ocode := encode_octic_masks_arbitrary F U X f hU hsub xu (fun _ => mem_filter)
    lim rank surj join inj inter
  rw [xcode] at ocode
  let H := septNoSixHigh p j
  have known (v : ℕ) (hv : v ∈ H) : v ∈ F.image f := by
    simp only [H,septNoSixHigh,List.mem_cons] at hv
    rcases hv with e|e|e
    · rw [e,← tcode]; exact mem_image_of_mem _ htop
    · rw [e,← dcode]; exact mem_image_of_mem _ hD
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp ((ocode v).mp e)
      exact mem_image_of_mem _ (mem_filter.mp hA).1
  have accept (M : List ℕ) (inc : ∀ v ∈ H, v ∈ M) (A : Finset V) (hA : A ∈ F) :
      septNoSixAllow M (f A) = true := by
    have r := rank _ (hsub _ hA)
    by_cases h : A.card ≤ 5
    · simp [septNoSixAllow,r,h]
    have up := (card_le_card (hsub _ hA)).trans_eq hU
    have n6 := h6 _ hA
    have mt : f A ∈ H := by
      rcases (show A.card = 7 ∨ A.card = 8 ∨ A.card = 9 by omega) with t|t|t
      · rw [one A hA t,dcode]
        simp [H,septNoSixHigh]
      · have e := (ocode (f A)).mpr (mem_image_of_mem f (mem_filter.mpr ⟨hA,t⟩))
        simp [H,septNoSixHigh,e]
      · have e := widthTop _ (lim _) (r.trans t)
        simp [H,septNoSixHigh,e]
    simp [septNoSixAllow,inc _ mt]
  have ac : a ≤ p := card_le_card inter_subset_left
  have bc : b ≤ 7-p := by
    have w := card_le_card (inter_subset_left : ((D \ X) ∩ P) ⊆ D \ X)
    have eq : D \ X = D \ (D ∩ X) := by ext z; simp
    have c : (D \ X).card = 7-p := by rw [eq,card_sdiff_of_subset inter_subset_left,d7]
    exact w.trans_eq c
  have cc : c ≤ j := card_le_card inter_subset_left
  have dc : d ≤ 2-j := by
    have w := card_le_card (inter_subset_left : ((O \ X) ∩ P) ⊆ O \ X)
    have eq : O \ X = O \ (O ∩ X) := by ext z; simp
    have c : (O \ X).card = 2-j := by rw [eq,card_sdiff_of_subset inter_subset_left,o2]
    exact w.trans_eq c
  have eligible : f P ∈ septNormalizedFives p j := by
    apply List.mem_filter.mpr
    refine ⟨?_,?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨b,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨c,List.mem_range.mpr (by omega),?_⟩
      exact List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),pcode.symm⟩
    have cmp : genericCompatible H (septNoSixAllow H) (f P) 0 = true := by
      apply List.all_eq_true.mpr
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · simpa using accept H (fun _ h => h) P hP
      · obtain ⟨A,hA,rfl⟩ := mem_image.mp (known _ hv)
        simpa [← join] using accept H (fun _ h => h) _ (hu _ hP _ hA)
    rw [rank _ (hsub _ hP),p5]
    simpa only [beq_self_eq_true,Bool.true_and] using cmp
  let M := f P :: H
  have belongs : M.toFinset ⊆ F.image f := by
    intro a ha
    rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with e|e
    · rw [e]; exact mem_image_of_mem _ hP
    · exact known _ e
  exact profileCertificate_sound F U f hsub hu hmin lim rank surj join inj M (septNoSixAllow M)
    true _ _ (accept M (fun _ => List.mem_cons_of_mem _)) (by simp) belongs
    (septFiveChecked p j p7 j2 hcount _ eligible)

#print axioms cardinalityWeighted_nine_multiple_octics_one_seven_no_six
end UnionClosedBoundary
