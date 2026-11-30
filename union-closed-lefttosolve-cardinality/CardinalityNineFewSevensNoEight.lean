import CardinalityNineTwoSixOneSevenTables
import CardinalityNineTwinLowSupport

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

private def profileHigh (k : ℕ) (extras : List ℕ) : List ℕ :=
  extras ++ (sevens k).reverse ++ [511]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 400000 in
/-- Exactly one or two seven-sets, with no eight-set. When one seven-set
exists, a sextic meeting its paired complement controls all possible further
members. For two seven-sets, one sextic, or the existence of a triple when
there is no sextic, supplies the necessary score anchors. -/
theorem cardinalityWeighted_nine_no_eight_few_sevens
    (F : Finset (Finset V)) (U : Finset V) (k : ℕ)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hn8 : ∀ A ∈ F, A.card ≠ 8)
    (hk : k = 1 ∨ k = 2)
    (hE : (F.filter (fun A => A.card = 7)).card = k) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let E := F.filter (fun A => A.card = 7)
  have eK : E.card = k := hE
  obtain ⟨enc,lim,rank,surj,join,inj,image⟩ := encode_nine_choose_sevens_full F U E k
    hU hsub hu hn8 eK (by omega) (fun _ hx => mem_filter.mp hx)
  have top (A : Finset V) (hA : A ∈ F) (rk : A.card = 9) : enc A = 511 :=
    widthTop _ (lim _) ((rank _ (hsub _ hA)).trans rk)
  have onE (a : ℕ) : a ∈ sevens k ↔ a ∈ E.image enc := by
    rw [image]
    simp [sevens,List.mem_map,mem_image]
  have eligible (A : Finset V) (hA : A ∈ F) : enc A ∈ rankBoard k A.card := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (lim _),?_⟩
    simp only [rank _ (hsub _ hA),beq_self_eq_true,Bool.true_and]
    unfold sevenGood
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ((onE _).mp hd)
    obtain ⟨hBF,hB7⟩ := mem_filter.mp hB
    have hF := hu _ hA _ hBF
    have hi := card_le_card (hsub _ hF)
    rw [hU] at hi
    have lo := card_le_card (subset_union_right : B ⊆ A ∪ B)
    by_cases e : (A ∪ B).card = 7
    · have eq : A ∪ B = B := (eq_of_subset_of_card_le subset_union_right (by omega :
        (A ∪ B).card ≤ B.card)).symm
      simp [← join,eq]
    · have r : (A ∪ B).card = 9 := by have := hn8 _ hF; omega
      simp [← join,top _ hF r]
  have run (s : List ℕ) (hex : ∀ a ∈ s, a ∈ F.image enc)
      (ex tri : Bool) (q : ℕ) (L : List (List ℕ))
      (hS : ∀ A ∈ F, A.card = 6 → ex = true → enc A ∈ s)
      (ht : ∀ A ∈ F, tri = false → A.card ≠ 3)
      (c : certificate (profileHigh k s) ex tri q L) :
      ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
    apply noEightCertificate_sound F U enc hsub hu hmin hn8 hU lim rank surj join inj
      (profileHigh k s) ex tri q L _ ht _ c
    · intro A hA h
      rcases h with ⟨r,he⟩|r|r
      · simp [profileHigh,hS _ hA r he]
      · have hh := (onE (enc A)).mpr (mem_image_of_mem enc (mem_filter.mpr ⟨hA,r⟩))
        simp [profileHigh,hh]
      · simp [profileHigh,top _ hA r]
    · intro a ha
      simp only [List.mem_toFinset,profileHigh,List.mem_append,List.mem_reverse,List.mem_singleton] at ha
      rcases ha with (h|h)|h
      · exact hex _ h
      · obtain ⟨B,hB,rfl⟩ := mem_image.mp ((onE _).mp h)
        exact mem_image_of_mem _ (mem_filter.mp hB).1
      · rw [h,← top _ htop hU]
        exact mem_image_of_mem _ htop
  rcases hk with h1|h2
  · subst h1
    obtain ⟨D,hD⟩ := card_eq_one.mp eK
    have mD : D ∈ E := by rw [hD]; exact mem_singleton_self _
    obtain ⟨hDF,d7⟩ := mem_filter.mp mD
    have ed : enc D = 508 := by
      have h := (onE (enc D)).mpr (mem_image_of_mem enc mD)
      simpa [sevens,nineSeven] using h
    have onlyD (A : Finset V) (ha : A ∈ F) (h7 : A.card = 7) : A = D := by
      have e : A ∈ E := mem_filter.mpr ⟨ha,h7⟩
      rwa [hD,mem_singleton] at e
    by_cases hs : ∃ A ∈ F, A.card = 6 ∧ enc A ∈ twinSixes
    swap
    · refine cardinalityWeighted_nine_twin_low_support F U D htop hU hDF d7 hsub hu hmin hn8 ?_
      intro A ha hAU hp
      have s := card_le_card (hsub _ ha)
      rw [hU] at s
      have c := hn8 _ ha
      have no9 : A.card ≠ 9 := fun r => hAU (eq_of_subset_of_card_le (hsub _ ha) (by omega))
      have unionU : A ∪ D = U := by
        apply Subset.antisymm (union_subset (hsub _ ha) (hsub _ hDF))
        intro x hx
        by_cases h : x ∈ D
        · exact mem_union_right _ h
        · exact mem_union_left _ (hp (mem_sdiff.mpr ⟨hx,h⟩))
      by_contra! hb
      have h6 : A.card = 6 := by
        by_contra! not6
        have h7 : A.card = 7 := by omega
        have eq := onlyD _ ha h7
        rw [eq,union_idempotent] at unionU
        rw [← unionU,d7] at hU
        omega
      have h := eligible A ha
      rw [h6] at h
      have j : enc A ||| 508 = 511 := by rw [← ed,← join,unionU,top _ htop hU]
      exact hs ⟨A,ha,h6,List.mem_filter.mpr ⟨h,by simp [j]⟩⟩
    obtain ⟨A,ha,a6,htwin⟩ := hs
    let a := enc A
    have ut : a ||| 508 = 511 := beq_iff_eq.mp (List.mem_filter.mp htwin).2
    by_cases hasOther : ∃ B ∈ F, B.card = 6 ∧ B ≠ A
    · obtain ⟨B,hB,b6,bne⟩ := hasOther
      let b := enc B
      have abne : b ≠ a := fun h => bne (inj _ (hsub _ hB) _ (hsub _ ha) h)
      have hF := hu _ ha _ hB
      have lo : 6 < (A ∪ B).card := by
        by_contra! h
        exact bne ((eq_of_subset_of_card_le subset_union_right (by omega : (A ∪ B).card ≤ B.card)).trans
          (eq_of_subset_of_card_le subset_union_left (by omega : (A ∪ B).card ≤ A.card)).symm)
      have hi := card_le_card (hsub _ hF)
      rw [hU] at hi
      have r9 : (A ∪ B).card = 9 := by
        by_contra! h
        have r7 : (A ∪ B).card = 7 := by have := hn8 _ hF; omega
        have eq := onlyD _ hF r7
        have c : a ||| b = 508 := by rw [← join,eq,ed]
        have rr : (a ||| b) ||| 508 = 508 := by rw [c,Nat.or_self]
        rw [Nat.or_comm a b,Nat.or_assoc,ut] at rr
        have bad := congrArg (fun n : ℕ => n.testBit 0) rr
        rw [Nat.testBit_or,show Nat.testBit 511 0 = true by decide,
          show Nat.testBit 508 0 = false by decide] at bad
        simp at bad
      have h : b ∈ rankBoard 1 6 := b6 ▸ eligible B hB
      have c : a ||| b = 511 := by rw [← join,top _ hF r9]
      have hbb : b ∈ secondSixes a := List.mem_filter.mpr ⟨h,by simp [abne,c]⟩
      have cert := e1TwoCertificate a htwin b hbb
      apply run [a,b] _ false true 508 (rawGroups (certTwo a b) false true 508) _ _ cert
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl
        · exact mem_image_of_mem _ ha
        · exact mem_image_of_mem _ hB
      · simp
      · simp
    have cert := e1ExactCertificate a htwin
    apply run [a] _ true true (e1ExactData a).1 (e1ExactData a).2 _ _ cert
    · simpa [a] using mem_image_of_mem enc ha
    · intro B hB b6 _
      have eq : B = A := by
        by_contra h
        exact hasOther ⟨B,hB,b6,h⟩
      simp [eq,a]
    · simp
  · subst h2
    by_cases hasSix : ∃ A ∈ F, A.card = 6
    · obtain ⟨A,ha,a6⟩ := hasSix
      let a := enc A
      have h : a ∈ rankBoard 2 6 := a6 ▸ eligible A ha
      have c := e2SixCertificate a h
      apply run [a] _ false true (e2SixData a).1 (e2SixData a).2 _ _ c
      · simpa [a] using mem_image_of_mem enc ha
      · simp
      · simp
    by_cases hasTri : ∃ A ∈ F, A.card = 3
    · obtain ⟨A,ha,a3⟩ := hasTri
      let a := enc A
      have h : a ∈ rankBoard 2 3 := a3 ▸ eligible A ha
      have c := e2TripleCertificate a h
      apply run [a] _ true true (e2TripleData a).1 (e2TripleData a).2 _ _ c
      · simpa [a] using mem_image_of_mem enc ha
      · exact fun B hB b6 _ => False.elim (hasSix ⟨B,hB,b6⟩)
      · simp
    apply run [] (by simp) true false 499 e2NoneGroups _ _ e2NoneCertificate
    · exact fun B hB b6 _ => False.elim (hasSix ⟨B,hB,b6⟩)
    · exact fun B hB _ b3 => hasTri ⟨B,hB,b3⟩

#print axioms cardinalityWeighted_nine_no_eight_few_sevens
end UnionClosedBoundary
