import CardinalityNineSingleOuterTables

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 12000 in
/-- Weighted certificate dispatch for the relabeled unique-octic case
with exactly one exterior seven-set. -/
theorem cardinalityWeighted_nine_single_outer_normalized
    (F : Finset (Finset V)) (U : Finset V) (enc : Finset V → ℕ) (x : V) (m l : ℕ)
    (hU : U.card = 9) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (lim : ∀ A, enc A < 512) (rank : ∀ A ⊆ U, width (enc A) = A.card)
    (surj : ∀ a < 512, ∃ A ⊆ U, enc A = a)
    (join : ∀ A B, enc (A ∪ B) = enc A ||| enc B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B)
    (bitx : ∀ A, (enc A).testBit 8 = true ↔ x ∈ A)
    (h7out : ∀ A ∈ F, A.card = 7 → x ∈ A → enc A = 508)
    (h7ins : ∀ A ∈ F, A.card = 7 → x ∉ A → enc A ∈ innerSevenCodes m)
    (h8 : ∀ A ∈ F, A.card = 8 → enc A = 255)
    (hm : m ≤ 6) (hl : l ≤ 6) (cond : m = 0 ∨ l = 0)
    (hL : ∀ a ∈ oneOuterHigh m l [], a ∈ F.image enc)
    (hsmall : m = 0 → ∀ A ∈ F, enc A ∈ outerSixCodes 6 → enc A ∈ outerSixCodes l) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  have h9 (A : Finset V) (hA : A ∈ F) (a9 : A.card = 9) : enc A = 511 :=
    widthTop _ (lim _) ((rank _ (hsub _ hA)).trans a9)
  have cap (A : Finset V) (ha : A ∈ F) : A.card ≤ 9 := (card_le_card (hsub _ ha)).trans_eq hU
  have sb (a : ℕ) (ha : a ∈ outerSevenBase 1) : a ∈ F.image enc := by
    exact hL a (by simp [oneOuterHigh,ha])
  have lowNotBasic (A : Finset V) (ha : A ∈ F) (rk : A.card ≤ 6) :
      enc A ∉ outerSevenBase 1 := by
    intro h
    have b : ∀ a ∈ outerSevenBase 1, 7 ≤ width a := by decide +kernel
    have q := b _ h
    rw [rank _ (hsub _ ha)] at q
    omega
  have compatible (H : List ℕ) (ok : ℕ → Bool) (known : ∀ a ∈ H, a ∈ F.image enc)
      (hok : ∀ A ∈ F, ok (enc A) = true) (A : Finset V) (ha : A ∈ F) :
      genericCompatible H ok (enc A) 0 = true := by
    apply List.all_eq_true.mpr
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · simpa using hok _ ha
    · obtain ⟨B,hB,rfl⟩ := mem_image.mp (known _ hb)
      simpa [← join] using hok _ (hu _ ha _ hB)
  have solve (H : List ℕ) (ok : ℕ → Bool)
      (known : ∀ a ∈ H, a ∈ F.image enc) (hsome : ∀ A ∈ F, ok (enc A) = true)
      (wit : ∃ q G, profileCertificate H ok true q G) :
      ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
    obtain ⟨q,G,w⟩ := wit
    exact profileCertificate_sound F U enc hsub hu hmin lim rank surj join inj H ok true q G
      hsome (by simp) (fun a ha => known _ (List.mem_toFinset.mp ha)) w
  by_cases heavy : ∃ A ∈ F, A.card = 6 ∧ enc A &&& 259 = 259
  · obtain ⟨D,hD,d6,dense⟩ := heavy
    let a := enc D
    have baseAllow (H : List ℕ) (hH : ∀ b ∈ outerSevenBase 1, b ∈ H)
        (A : Finset V) (ha : A ∈ F) : outerSevenAllowed H true true true (enc A) = true := by
      have r := rank _ (hsub _ ha)
      have c := cap _ ha
      by_cases h : A.card ≤ 5
      · simp [outerSevenAllowed,r,h]
      rcases (show A.card = 6 ∨ A.card = 7 ∨ A.card = 8 ∨ A.card = 9 by omega) with ht|ht|ht|ht
      · simp [outerSevenAllowed,r,ht]
      · by_cases xin : x ∈ A
        · have k := hH (enc A) (by rw [h7out _ ha ht xin]; decide)
          simp [outerSevenAllowed,k]
        · have bit0 : (enc A).testBit 8 = false := Bool.eq_false_iff.mpr (fun h => xin ((bitx A).mp h))
          simp [outerSevenAllowed,r,ht,bit0]
      · have k := hH (enc A) (by rw [h8 _ ha ht]; decide)
        simp [outerSevenAllowed,k]
      · have k := hH (enc A) (by rw [h9 _ ha ht]; decide)
        simp [outerSevenAllowed,k]
    have eligible : a ∈ outerOneHeavyCandidates := by
      apply List.mem_filter.mpr
      refine ⟨?_,beq_iff_eq.mpr dense⟩
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (lim _),?_⟩
      have cmp := compatible _ _ sb (baseAllow _ (fun _ hb => hb)) D hD
      simp [a,rank _ (hsub _ hD),d6,lowNotBasic _ hD (by omega),cmp]
    refine solve (a :: outerSevenBase 1) (outerSevenAllowed (a :: outerSevenBase 1) true true true)
      ?_ (baseAllow (a :: outerSevenBase 1) (fun _ hb => List.mem_cons_of_mem _ hb)) ?_
    · intro b hb
      rcases List.mem_cons.mp hb with e|e
      · rw [e]; exact mem_image_of_mem enc hD
      · exact sb _ e
    · exact ⟨_,_,outerOneHeavyCert a eligible⟩
  have known0 (a : ℕ) (ha : a ∈ oneOuterHigh m 0 []) : a ∈ F.image enc := by
    apply hL a
    have p : a ∈ outerSevenBase 1 ++ innerSevenCodes m := by
      simpa only [oneOuterHigh,outerSixCodes,List.range_zero,List.map_nil,List.append_nil] using ha
    simpa only [oneOuterHigh,List.append_nil] using
      (List.mem_append.mpr (Or.inl p) : a ∈ (outerSevenBase 1 ++ innerSevenCodes m) ++ outerSixCodes l)
  have addHigh (k : ℕ) (s : List ℕ) (A : Finset V) (ha : A ∈ F) (r7 : 7 ≤ A.card) :
      enc A ∈ oneOuterHigh m k s := by
    have hi := cap _ ha
    rcases (show A.card = 7 ∨ A.card = 8 ∨ A.card = 9 by omega) with r|r|r
    · by_cases c : x ∈ A
      · have q : enc A ∈ outerSevenBase 1 := by rw [h7out _ ha r c]; decide
        simp [oneOuterHigh,q]
      · simp [oneOuterHigh,h7ins _ ha r c]
    · have b : enc A ∈ outerSevenBase 1 := by rw [h8 _ ha r]; decide
      simp [oneOuterHigh,b]
    · have b : enc A ∈ outerSevenBase 1 := by rw [h9 _ ha r]; decide
      simp [oneOuterHigh,b]
  have allowRank (H : List ℕ) (six : Bool) (five : Option (List ℕ))
      (large : ∀ A ∈ F, 7 ≤ A.card → enc A ∈ H)
      (sixes : ∀ A ∈ F, A.card = 6 → six = true ∨ enc A ∈ H)
      (fives : ∀ A ∈ F, A.card = 5 → (five.map (·.contains (enc A))).getD true = true)
      (A : Finset V) (hA : A ∈ F) : oneOuterAllowed H six five (enc A) = true := by
    have r := rank _ (hsub _ hA)
    by_cases h5 : A.card ≤ 5
    · by_cases j : A.card = 5
      · have q := fives _ hA j
        rw [oneOuterAllowed,r,j,q]
        simp
      · simp [oneOuterAllowed,r,h5,j]
    by_cases h6 : A.card = 6
    · rcases sixes _ hA h6 with c|c
      · have neq : enc A &&& 259 ≠ 259 := fun h => heavy ⟨A,hA,h6,h⟩
        simp [oneOuterAllowed,r,h6,c,neq]
      · simp [oneOuterAllowed,c]
    · have q := large _ hA (by omega)
      simp [oneOuterAllowed,q]
  have elig (H : List ℕ) (six : Bool) (r : ℕ) (A : Finset V) (ha : A ∈ F)
      (hr : A.card = r) (hmiss : enc A ∉ H)
      (known : ∀ a ∈ H, a ∈ F.image enc)
      (hok : ∀ B ∈ F, oneOuterAllowed H six none (enc B) = true) :
      enc A ∈ oneOuterEligible H six none r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (lim _),?_⟩
    have c := compatible _ _ known hok A ha
    simp [rank _ (hsub _ ha),hr,hmiss,c]
  let H0 := oneOuterHigh m 0 []
  have allow0 : ∀ A ∈ F, oneOuterAllowed H0 true none (enc A) = true :=
    allowRank _ _ _ (addHigh 0 []) (by simp) (by simp)
  by_cases hmany : 4 ≤ m
  · have hM : m ∈ [4,5,6] := by
      rcases (show m = 4 ∨ m = 5 ∨ m = 6 by omega) with rfl|rfl|rfl <;> decide
    exact solve H0 _ known0 allow0 ⟨_,_,oneOuterManyInnerCert m hM⟩
  have lowNotH (A : Finset V) (ha : A ∈ F) (h5 : A.card ≤ 6) : enc A ∉ H0 := by
    intro h
    have hex : ∀ j ∈ innerSevenCodes m, width j = 7 := by
      intro j hj
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
      have C : ∀ t ∈ List.range 6, width (innerSevenCode t) = 7 := by decide +kernel
      exact C _ (List.mem_range.mpr ((List.mem_range.mp ht).trans_le hm))
    simp only [H0,oneOuterHigh,outerSixCodes,List.range_zero,List.map_nil,List.append_nil,
      List.mem_append] at h
    rcases h with h|h
    · exact lowNotBasic A ha h5 h
    · have q := hex _ h
      rw [rank _ (hsub _ ha)] at q
      omega
  by_cases hS : ∃ A ∈ F, A.card = 6 ∧ enc A ∉ exceptionalSixes m
  · obtain ⟨D,hD,d6,dNot⟩ := hS
    let a := enc D
    have ha : a ∈ oneUsefulSixes m :=
      List.mem_filter.mpr ⟨elig H0 true 6 D hD d6 (lowNotH _ hD (by omega)) known0 allow0,by simp [a,dNot]⟩
    have cert := oneOuterStrongSixCert m (by omega) a ha
    have kA (b : ℕ) (hb : b ∈ sixAnchorHigh m a) : b ∈ F.image enc := by
      rcases List.mem_cons.mp hb with e|e
      · rw [e]; exact mem_image_of_mem enc hD
      · exact known0 _ e
    have hA : ∀ A ∈ F, oneOuterAllowed (sixAnchorHigh m a) true none (enc A) = true :=
      allowRank _ _ _ (fun A ha hi => List.mem_cons_of_mem _ (addHigh 0 [] A ha hi)) (by simp) (by simp)
    exact solve _ _ kA hA ⟨_,_,cert⟩
  let s := (exceptionalInnerSixes m).filter (fun a => a ∈ F.image enc)
  have sub : s ∈ (exceptionalInnerSixes m).sublists := List.mem_sublists.mpr List.filter_sublist
  let H := oneOuterHigh m l s
  have ke (a : ℕ) (ha : a ∈ H) : a ∈ F.image enc := by
    simp only [H,oneOuterHigh,List.mem_append] at ha
    rcases ha with ((hai|hai)|hai)|hai
    · exact sb _ hai
    · exact hL _ (by simp [oneOuterHigh,hai])
    · exact hL _ (by simp [oneOuterHigh,hai])
    · exact of_decide_eq_true ((List.mem_filter.mp hai).2)
  have actualSix (A : Finset V) (ha : A ∈ F) (r6 : A.card = 6) : enc A ∈ H := by
    have hh : enc A ∈ exceptionalSixes m := by
      by_contra j
      exact hS ⟨A,ha,r6,j⟩
    rcases List.mem_append.mp hh with h|h
    · have hon : enc A ∈ s := List.mem_filter.mpr ⟨h,decide_eq_true (mem_image_of_mem enc ha)⟩
      simp [H,oneOuterHigh,hon]
    · by_cases e : m = 0
      · have ok : enc A ∈ outerSixCodes 6 := by simpa [e] using h
        simp [H,oneOuterHigh,hsmall e A ha ok]
      · simp [e] at h
  have all0 : ∀ A ∈ F, oneOuterAllowed H false none (enc A) = true :=
    allowRank _ _ _ (addHigh l s) (fun A ha r => Or.inr (actualSix A ha r)) (by simp)
  let data := oneOuterResidualData m l s
  obtain bad|⟨cert,more⟩ := oneOuterExactCert m l (by omega) hl cond s sub
  · have both : exactPairsOk H = true := by
      apply List.all_eq_true.mpr
      intro a ha
      apply List.all_eq_true.mpr
      intro b hb
      obtain ⟨A,hA,rfl⟩ := mem_image.mp (ke a ha)
      obtain ⟨B,hB,rfl⟩ := mem_image.mp (ke b hb)
      rw [← join]
      exact all0 _ (hu _ hA _ hB)
    exact False.elim (Bool.noConfusion (both.symm.trans bad))
  by_cases enough : ∀ A ∈ F, A.card = 5 →
      (data.allowedFives.map (·.contains (enc A))).getD true = true
  · exact solve H _ ke (allowRank _ _ _ (addHigh l s) (fun A ha r => Or.inr (actualSix A ha r)) enough)
      ⟨_,_,cert⟩
  push Not at enough
  obtain ⟨A,hA,a5,weak⟩ := enough
  have rankHigh : ∀ a ∈ H, 6 ≤ width a := by
    intro a ha
    simp only [H,oneOuterHigh,List.mem_append] at ha
    rcases ha with ((ha|ha)|ha)|ha
    · have ok : ∀ a ∈ outerSevenBase 1, 6 ≤ width a := by decide +kernel
      exact ok _ ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have ok : ∀ i ∈ List.range 6, 6 ≤ width (innerSevenCode i) := by decide +kernel
      exact ok _ (List.mem_range.mpr ((List.mem_range.mp hi).trans_le hm))
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have ok : ∀ i ∈ List.range 6, 6 ≤ width (outerSixCode i) := by decide +kernel
      exact ok _ (List.mem_range.mpr ((List.mem_range.mp hi).trans_le hl))
    · have ok : ∀ m ∈ List.range 4, ∀ a ∈ exceptionalInnerSixes m, 6 ≤ width a := by decide +kernel
      exact ok m (List.mem_range.mpr (by omega)) a (List.mem_filter.mp ha).1
  have noH : enc A ∉ H := by
    intro ha
    have q := rankHigh _ ha
    rw [rank _ (hsub _ hA),a5] at q
    omega
  have w := (more (enc A) (elig H false 5 A hA a5 noH ke all0)).resolve_left weak
  let M := enc A :: H
  have km (a : ℕ) (ha : a ∈ M) : a ∈ F.image enc := by
    rcases List.mem_cons.mp ha with e|e
    · rw [e]; exact mem_image_of_mem enc hA
    · exact ke _ e
  exact solve M _ km (allowRank _ _ _
    (fun D hD d7 => List.mem_cons_of_mem _ (addHigh l s D hD d7))
    (fun D hD d6 => Or.inr (List.mem_cons_of_mem _ (actualSix D hD d6))) (by simp))
      ⟨_,_,w⟩

#print axioms cardinalityWeighted_nine_single_outer_normalized
end UnionClosedBoundary
