import CardinalityNineOneOcticLabels
import CardinalityEightComplete

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

private theorem cardinalityWeighted_eight_with_added_top
    (F : Finset (Finset V)) (U O : Finset V)
    (htop : U ∈ F) (hO : O ∈ F) (hc : O.card = 8) (hU : U.card = 9)
    (hOU : O ⊆ U)
    (hsub : ∀ A ∈ F, A ≠ U → A ⊆ O)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let G := F.filter (fun A => A ⊆ O)
  have hOG : O ∈ G := mem_filter.mpr ⟨hO,Subset.rfl⟩
  have hUG : U ∉ G := by
    intro h
    have := card_le_card (mem_filter.mp h).2
    omega
  have eq : F = insert U G := by
    ext A
    rw [mem_insert]
    constructor
    · intro h
      by_cases e : A = U
      · exact Or.inl e
      · exact Or.inr (mem_filter.mpr ⟨h,hsub _ h e⟩)
    · rintro (rfl|h)
      · exact htop
      · exact (mem_filter.mp h).1
  have huG (A : Finset V) (ha : A ∈ G) (B : Finset V) (hb : B ∈ G) : A ∪ B ∈ G :=
    mem_filter.mpr ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,
      union_subset (mem_filter.mp ha).2 (mem_filter.mp hb).2⟩
  have gu : (G.biUnion id).card ≤ 8 := by
    rw [← hc]
    apply card_le_card
    intro x hx
    obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hA).2 hxA
  obtain ⟨k,hk⟩ := cardinalityWeighted_eight G
    ⟨O,hOG,card_pos.mp (by omega)⟩ huG gu
  have ko : k ∈ O := by
    by_contra hn
    have hef : G.filter (fun A => k ∈ A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hA,hkA⟩ := mem_filter.mp ha
      exact hn ((mem_filter.mp hA).2 hkA)
    have hh : O.card+1 ≤ ∑ A ∈ G.filter (fun A => k ∉ A), (A.card+1) :=
      single_le_sum (f := fun A => A.card+1) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hOG,hn⟩)
    rw [hef,sum_empty] at hk
    omega
  refine ⟨k,(score_nonneg_iff F k).mp ?_⟩
  have hs := (score_nonneg_iff G k).mpr hk
  rw [eq]
  unfold score
  rw [sum_insert hUG]
  have ht : contribution k U = U.card := by simp [contribution,hOU ko]
  rw [ht]
  change 0 ≤ (U.card : ℤ) + score G k
  omega

set_option maxRecDepth 6000 in
/-- Nine points, a unique eight-set, and all seven-sets inside it. Among the
sets containing the missing point, a maximal proper member and possibly
one more sextic provide the score certificate. -/
theorem cardinalityWeighted_nine_unique_octic_no_outer_seven
    (F : Finset (Finset V)) (U O : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (hO : O ∈ F) (ho : O.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (unique : ∀ A ∈ F, A.card = 8 → A = O)
    (insideSeven : ∀ A ∈ F, A.card = 7 → A ⊆ O) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  have hOU := hsub _ hO
  have c := card_sdiff_of_subset hOU
  rw [hU,ho] at c
  obtain ⟨x,hx⟩ := card_eq_one.mp c
  have xU : x ∈ U := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _)).1
  have xO : x ∉ O := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _)).2
  have inside (A : Finset V) (ha : A ∈ F) (hh : x ∉ A) : A ⊆ O := by
    intro a hA
    by_contra h
    have e := mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hsub _ ha hA,h⟩)
    exact hh (e ▸ hA)
  have bound (A : Finset V) (ha : A ∈ F) (hAU : A ≠ U) (hAO : A ≠ O) : A.card < 8 := by
    have high := card_le_card (hsub _ ha)
    rw [hU] at high
    have no9 : A.card ≠ 9 := fun r => hAU (eq_of_subset_of_card_le (hsub _ ha) (by omega))
    have no8 : A.card ≠ 8 := fun r => hAO (unique _ ha r)
    omega
  have outsideCap (A : Finset V) (ha : A ∈ F) (hAU : A ≠ U) (hxa : x ∈ A) :
      A.card ≤ 6 := by
    have hlt := bound A ha hAU (fun e => xO (e ▸ hxa))
    have not7 : A.card ≠ 7 := fun e => xO (insideSeven _ ha e hxa)
    omega
  let outerSet := F.filter (fun A => A ≠ U ∧ x ∈ A)
  by_cases houter : outerSet.Nonempty
  swap
  · apply cardinalityWeighted_eight_with_added_top F U O htop hO ho hU hOU _ hu
    intro A hA hne
    apply inside _ hA
    intro h
    exact houter ⟨A,mem_filter.mpr ⟨hA,hne,h⟩⟩
  obtain ⟨D,hD0,maximal⟩ := exists_max_image outerSet Finset.card houter
  obtain ⟨hD,hDU,xD⟩ := mem_filter.mp hD0
  have d3 := hmin _ hD (⟨x,xD⟩ : D.Nonempty)
  have d6 := outsideCap _ hD hDU xD
  let r : Fin 4 := ⟨D.card-3,by omega⟩
  have rd : D.card = r.val+3 := by dsimp [r]; omega
  have main (enc : Finset V → ℕ)
      (lim : ∀ A, enc A < 512) (rank : ∀ A ⊆ U, width (enc A) = A.card)
      (surj : ∀ a < 512, ∃ A ⊆ U, enc A = a)
      (join : ∀ A B, enc (A ∪ B) = enc A ||| enc B)
      (inj : ∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B)
      (hbit : ∀ A, (enc A).testBit 8 = true ↔ x ∈ A) (eO : enc O = 255)
      (H : List ℕ) (cap inCap : ℕ) (five : Bool) (q : ℕ) (L : List (List ℕ))
      (hOin : 255 ∈ H) (htin : 511 ∈ H)
      (hk : ∀ a ∈ H, a ∈ F.image enc)
      (hc : ∀ A ∈ F, enc A ∉ H →
        (x ∈ A → A.card ≤ cap) ∧ (x ∉ A → A.card ≤ inCap) ∧
        (five = true → A.card = 5 → enc A = 31))
      (cert : profileCertificate H (octicAllowed H cap inCap five) true q L) :
      ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
    apply profileCertificate_sound F U enc hsub hu hmin lim rank surj join inj
      H (octicAllowed H cap inCap five) true q L _ (by simp)
      (fun a ha => hk _ (List.mem_toFinset.mp ha)) cert
    intro A hA
    by_cases hh : enc A ∈ H
    · simp [octicAllowed,hh]
    have wA := rank _ (hsub _ hA)
    have eU : enc U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
    have hneU : A ≠ U := fun e => hh (by rwa [e,eU])
    have hneO : A ≠ O := fun e => hh (by rwa [e,eO])
    obtain ⟨out,ins,fi⟩ := hc _ hA hh
    have lt := bound _ hA hneU hneO
    have f2 : (!five || width (enc A) != 5 || enc A == 31) = true := by
      cases b : five
      · simp
      · by_cases e : A.card = 5
        · simp [fi b e]
        · simp [wA,e]
    unfold octicAllowed
    rw [f2]
    by_cases bx : x ∈ A
    · simp [hh,wA,lt,(hbit A).mpr bx,out bx]
    · have ff : (enc A).testBit 8 = false := by
        cases hhx : (enc A).testBit 8
        · rfl
        · exact False.elim (bx ((hbit A).mp hhx))
      simp [hh,wA,lt,ff,ins bx]
  by_cases second : ∃ B ∈ outerSet, B.card = 6 ∧ B ≠ D
  · obtain ⟨B,hB0,b6,bd⟩ := second
    have sixD : D.card = 6 := by have := maximal B hB0; omega
    obtain ⟨hB,hBU,xB⟩ := mem_filter.mp hB0
    have unionD : D ∪ B = U := by
      by_contra h
      have bb := outsideCap _ (hu _ hD _ hB) h (mem_union_left _ xD)
      have a : D = D ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
      have b : B = D ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
      exact bd (b.trans a.symm)
    have r3 : r = 3 := Fin.ext (by dsimp [r]; omega)
    obtain ⟨enc,lim,rank,surj,join,inj,hbit,eO,ed,eb⟩ :=
      encode_nine_point_octic U O D B r x hU hOU (hsub _ hD) (hsub _ hB) hx xD xB rd
        (Or.inr ⟨r3,b6,unionD⟩)
    have ed' : enc D = 287 := by rw [ed,r3]; rfl
    have eb' : enc B = 483 := eb.resolve_left hBU
    have eU : enc U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
    apply main enc lim rank surj join inj hbit eO doubleOutsideSix 6 7 false _ _
      (by decide) (by decide) _ _ octicTwoSix
    · intro a ha
      have hm : a = 287 ∨ a = 483 ∨ a = 255 ∨ a = 511 := by
        simpa [doubleOutsideSix] using ha
      rcases hm with e|e|e|e
      · rw [e,← ed']; exact mem_image_of_mem _ hD
      · rw [e,← eb']; exact mem_image_of_mem _ hB
      · rw [e,← eO]; exact mem_image_of_mem _ hO
      · rw [e,← eU]; exact mem_image_of_mem _ htop
    · intro A hA ha
      have au : A ≠ U := fun e => ha (by rw [e,eU]; decide)
      have ao : A ≠ O := fun e => ha (by rw [e,eO]; decide)
      exact ⟨outsideCap _ hA au,fun _ => by have := bound _ hA au ao; omega,by simp⟩
  obtain ⟨enc,lim,rank,surj,join,inj,hbit,eO,ed,_⟩ :=
    encode_nine_point_octic U O D U r x hU hOU (hsub _ hD) Subset.rfl hx xD xU rd (Or.inl rfl)
  have edr : enc D = octicOutside D.card := by rwa [← rd] at ed
  have eU : enc U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have fund (a : ℕ) (ha : a ∈ [enc D,255,511]) : a ∈ F.image enc := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with e|e|e
    · rw [e]; exact mem_image_of_mem _ hD
    · rw [e,← eO]; exact mem_image_of_mem _ hO
    · rw [e,← eU]; exact mem_image_of_mem _ htop
  have genericCap (C : ℕ) (hC : C = D.card) :
      ∀ A ∈ F, enc A ∉ octicBase C →
        (x ∈ A → A.card ≤ C) ∧ (x ∉ A → A.card ≤ 7) ∧
        (false = true → A.card = 5 → enc A = 31) := by
    intro A hA ha
    have au : A ≠ U := fun e => ha (by simp [octicBase,e,eU])
    have ao : A ≠ O := fun e => ha (by simp [octicBase,e,eO])
    refine ⟨?_,fun _ => by have := bound _ hA au ao; omega,by simp⟩
    intro hxA
    rw [hC]
    exact maximal A (mem_filter.mpr ⟨hA,au,hxA⟩)
  have knownBase (C : ℕ) (hC : C = D.card) :
      ∀ a ∈ octicBase C, a ∈ F.image enc := by
    intro a ha
    apply fund
    rw [edr,← hC]
    exact ha
  by_cases hd6 : D.card = 6
  swap
  · rcases (show D.card = 3 ∨ D.card = 4 ∨ D.card = 5 by omega) with d|d|d
    · exact main enc lim rank surj join inj hbit eO (octicBase 3) 3 7 false _ _
        (by decide) (by decide) (knownBase 3 d.symm) (genericCap 3 d.symm) octicLow3
    · exact main enc lim rank surj join inj hbit eO (octicBase 4) 4 7 false _ _
        (by decide) (by decide) (knownBase 4 d.symm) (genericCap 4 d.symm) octicLow4
    · exact main enc lim rank surj join inj hbit eO (octicBase 5) 5 7 false _ _
        (by decide) (by decide) (knownBase 5 d.symm) (genericCap 5 d.symm) octicLow5
  have ed6 : enc D = 287 := by rw [edr,hd6]; rfl
  have known6 (a : ℕ) (ha : a ∈ singleSixHigh) : a ∈ F.image enc := fund _ (by rwa [ed6])
  have outFive (A : Finset V) (ha : A ∈ F) (hA : enc A ∉ singleSixHigh) (hxA : x ∈ A) :
      A.card ≤ 5 := by
    have au : A ≠ U := fun e => hA (by rw [e,eU]; decide)
    have b := outsideCap _ ha au hxA
    by_contra! h
    have eq : A = D := by
      by_contra ne
      exact second ⟨A,mem_filter.mpr ⟨ha,au,hxA⟩,by omega,ne⟩
    exact hA (by rw [eq,ed6]; decide)
  have innerSeven (A : Finset V) (ha : A ∈ F) (hA : enc A ∉ singleSixHigh) :
      A.card ≤ 7 := by
    have au : A ≠ U := fun e => hA (by rw [e,eU]; decide)
    have ao : A ≠ O := fun e => hA (by rw [e,eO]; decide)
    have := bound _ ha au ao
    omega
  have valid7 (A : Finset V) (ha : A ∈ F) :
      octicAllowed singleSixHigh 5 7 false (enc A) = true := by
    by_cases hA : enc A ∈ singleSixHigh
    · simp [octicAllowed,hA]
    have hi := innerSeven _ ha hA
    have rr := rank _ (hsub _ ha)
    by_cases xx : x ∈ A
    · have := outFive _ ha hA xx
      simp [octicAllowed,rr,(hbit A).mpr xx,hA,show A.card < 8 by omega,this]
    · have h0 : (enc A).testBit 8 = false := Bool.eq_false_iff.mpr (fun h => xx ((hbit A).mp h))
      simp [octicAllowed,rr,h0,hA,show A.card < 8 by omega,hi]
  have companion (cap : ℕ) (va : ∀ A ∈ F, octicAllowed singleSixHigh 5 cap false (enc A) = true)
      (A : Finset V) (hA : A ∈ F) :
      genericCompatible singleSixHigh (octicAllowed singleSixHigh 5 cap false) (enc A) 0 = true := by
    unfold genericCompatible
    apply List.all_eq_true.mpr
    intro h hh
    rcases List.mem_cons.mp hh with rfl|hh
    · simpa using va _ hA
    · obtain ⟨B,hB,rfl⟩ := mem_image.mp (known6 _ hh)
      simpa [← join] using va _ (hu _ hA _ hB)
  by_cases highInside : ∃ A ∈ F, x ∉ A ∧ (A.card = 6 ∨ A.card = 7)
  · obtain ⟨A,hA,xa,ha⟩ := highInside
    have la : enc A < 256 := by
      by_contra! h
      have l := lim A
      have dd : (enc A / 256) % 2 = 1 := by omega
      have bit : (enc A).testBit 8 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        change decide ((enc A / 256) % 2 = 1) = true
        simp [dd]
      exact xa ((hbit A).mp bit)
    have ee : enc A ∈ insideHighAtSix := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr la,?_⟩
      have h := companion 7 valid7 A hA
      rcases ha with hr|hr <;> simp [rank _ (hsub _ hA),hr,h]
    let a := enc A
    have cf := octicInsideCertificates a ee
    apply main enc lim rank surj join inj hbit eO (singleSixPlus a) 5 7 false _ _
      (by simp [singleSixPlus,singleSixHigh]) (by simp [singleSixPlus,singleSixHigh]) _ _ cf
    · intro v hv
      rcases List.mem_cons.mp hv with e|e
      · rw [e]; exact mem_image_of_mem _ hA
      · exact known6 _ e
    · intro B hB nb
      have hh : enc B ∉ singleSixHigh := fun h => nb (List.mem_cons_of_mem _ h)
      exact ⟨outFive _ hB hh,fun _ => innerSeven _ hB hh,by simp⟩
  have inFive (A : Finset V) (ha : A ∈ F) (nh : enc A ∉ singleSixHigh) (xA : x ∉ A) :
      A.card ≤ 5 := by
    have b := innerSeven _ ha nh
    by_contra! h
    exact highInside ⟨A,ha,xA,by omega⟩
  have valid5 (A : Finset V) (ha : A ∈ F) :
      octicAllowed singleSixHigh 5 5 false (enc A) = true := by
    by_cases hA : enc A ∈ singleSixHigh
    · simp [octicAllowed,hA]
    have w : A.card ≤ 5 := by
      by_cases h : x ∈ A
      · exact outFive _ ha hA h
      · exact inFive _ ha hA h
    simp [octicAllowed,rank _ (hsub _ ha),w,hA,show A.card < 8 by omega]
  by_cases hFive : ∃ A ∈ F, A.card = 5 ∧ enc A ≠ 31
  · obtain ⟨A,ha,a5,a31⟩ := hFive
    let a := enc A
    have am : a ∈ octicFivesAtSix := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range.mpr (lim _),by simp [a,rank _ (hsub _ ha),a5,a31,companion 5 valid5 A ha]⟩
    have cf := octicFiveCertificates a am
    apply main enc lim rank surj join inj hbit eO (singleSixPlus a) 5 5 false _ _
      (by simp [singleSixPlus,singleSixHigh]) (by simp [singleSixPlus,singleSixHigh]) _ _ cf
    · intro v hv
      rcases List.mem_cons.mp hv with e|e
      · rw [e]; exact mem_image_of_mem _ ha
      · exact known6 _ e
    · intro B hB nb
      have hh : enc B ∉ singleSixHigh := fun h => nb (List.mem_cons_of_mem _ h)
      exact ⟨outFive _ hB hh,inFive _ hB hh,by simp⟩
  apply main enc lim rank surj join inj hbit eO singleSixHigh 5 5 true _ _
    (by decide) (by decide) known6 _ octicOneSixNoOtherLarge
  intro A ha hA
  exact ⟨outFive _ ha hA,inFive _ ha hA,fun _ h => by by_contra hn; exact hFive ⟨A,ha,h,hn⟩⟩

#print axioms cardinalityWeighted_nine_unique_octic_no_outer_seven
end UnionClosedBoundary
