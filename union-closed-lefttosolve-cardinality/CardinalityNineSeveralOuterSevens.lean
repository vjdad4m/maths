import CardinalityNineOuterSevenLabels

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 7500 in
/-- The unique-eight-set case with at least two seven-sets crossing its
omitted point. Two such seven-sets already force substantial overlap in
the lower ranks. When there are exactly two, only two special sextic masks
remain after checking one seventh or one ordinary sixth anchor. -/
theorem cardinalityWeighted_nine_unique_octic_many_outer_sevens
    (F : Finset (Finset V)) (U O : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 9) (hO : O ∈ F) (ho : O.card = 8)
    (hx : U \ O = {x})
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (unique : ∀ A ∈ F, A.card = 8 → A = O)
    (hE : 2 ≤ (F.filter (fun A => A.card = 7 ∧ x ∈ A)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let E := F.filter (fun A => A.card = 7 ∧ x ∈ A)
  obtain ⟨dis,e4⟩ := outer_seven_omissions F U O x hU ho (hsub _ hO) hx hsub hu unique
  let k := E.card
  obtain ⟨enc,lim,rank,surj,join,inj,bitx,eO,memE⟩ :=
    encode_nine_outer_sevens U O E k x hU (hsub _ hO) hx rfl e4
      (fun A hA => ⟨hsub _ (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩) dis
  have eU : enc U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have baseKnown (b : ℕ) (hb : b ∈ outerSevenBase k) : b ∈ F.image enc := by
    simp only [outerSevenBase,List.mem_cons] at hb
    rcases hb with e|e|e
    · rw [e,← eO]; exact mem_image_of_mem enc hO
    · rw [e,← eU]; exact mem_image_of_mem enc htop
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp ((memE _).mp e)
      exact mem_image_of_mem enc (mem_filter.mp hA).1
  have nbase (A : Finset V) (hA : A ∈ F)
      (hh : A.card ≤ 6 ∨ A.card = 7 ∧ x ∉ A) : enc A ∉ outerSevenBase k := by
    intro hv
    simp only [outerSevenBase,List.mem_cons] at hv
    rcases hv with e|e|e
    · rw [← eO] at e
      have eq := inj _ (hsub _ hA) _ (hsub _ hO) e
      rw [eq,ho] at hh
      omega
    · rw [← eU] at e
      have eq := inj _ (hsub _ hA) _ Subset.rfl e
      rw [eq,hU] at hh
      omega
    · obtain ⟨B,hB,hb⟩ := mem_image.mp ((memE _).mp e)
      obtain ⟨hBF,hB7,xB⟩ := mem_filter.mp hB
      have eq := inj _ (hsub _ hBF) _ (hsub _ hA) hb
      rw [← eq,hB7] at hh
      exact (hh.resolve_left (by omega)).2 xB
  have accept (xs : List ℕ) (six sev : Bool)
      (hs : ∀ A ∈ F, A.card = 6 → six = true ∨ enc A ∈ xs)
      (he : ∀ A ∈ F, A.card = 7 → x ∉ A → sev = true)
      (A : Finset V) (hA : A ∈ F) :
      outerSevenAllowed (xs ++ outerSevenBase k) six sev true (enc A) = true := by
    have ra := rank _ (hsub _ hA)
    have lo := card_le_card (hsub _ hA)
    rw [hU] at lo
    by_cases low : A.card ≤ 5
    · simp [outerSevenAllowed,ra,low]
    rcases (show A.card = 6 ∨ A.card = 7 ∨ A.card = 8 ∨ A.card = 9 by omega) with h6|h7|h8|h9
    · rcases hs _ hA h6 with es|es
      · simp [outerSevenAllowed,ra,h6,es]
      · simp [outerSevenAllowed,es]
    · by_cases inx : x ∈ A
      · have m := (memE (enc A)).mpr (mem_image_of_mem enc (mem_filter.mpr ⟨hA,h7,inx⟩))
        simp [outerSevenAllowed,outerSevenBase,m]
      · have h0 : (enc A).testBit 8 = false := Bool.eq_false_iff.mpr (fun h => inx ((bitx A).mp h))
        simp [outerSevenAllowed,ra,h7,h0,he _ hA h7 inx]
    · simp [outerSevenAllowed,outerSevenBase,unique _ hA h8,eO]
    · have e : A = U := eq_of_subset_of_card_le (hsub _ hA) (by omega)
      simp [outerSevenAllowed,outerSevenBase,e,eU]
  have run (xs : List ℕ) (six sev : Bool)
      (hxK : ∀ a ∈ xs, a ∈ F.image enc)
      (hs : ∀ A ∈ F, A.card = 6 → six = true ∨ enc A ∈ xs)
      (he : ∀ A ∈ F, A.card = 7 → x ∉ A → sev = true)
      (cert : ∃ q L, profileCertificate (xs ++ outerSevenBase k)
        (outerSevenAllowed (xs ++ outerSevenBase k) six sev true) true q L) :
      ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
    obtain ⟨q,L,cert⟩ := cert
    apply profileCertificate_sound F U enc hsub hu hmin lim rank surj join inj _ _ true q L
      (accept xs six sev hs he) (by simp) _ cert
    intro a ha
    have m := List.mem_append.mp (List.mem_toFinset.mp ha)
    exact m.elim (hxK a) (baseKnown a)
  have elig (r : ℕ) (six sev : Bool) (A : Finset V)
      (ha : A ∈ F) (ra : A.card = r)
      (nb : enc A ∉ outerSevenBase k)
      (ok : ∀ B ∈ F, outerSevenAllowed (outerSevenBase k) six sev true (enc B) = true) :
      enc A ∈ outerSevenEligible k r six sev true := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (lim _),?_⟩
    have cp : genericCompatible (outerSevenBase k)
        (outerSevenAllowed (outerSevenBase k) six sev true) (enc A) 0 = true := by
      apply List.all_eq_true.mpr
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · simpa using ok _ ha
      · obtain ⟨B,hB,rfl⟩ := mem_image.mp (baseKnown _ hb)
        simpa [← join] using ok _ (hu _ ha _ hB)
    simp [rank _ (hsub _ ha),ra,nb,cp]
  have kL : 2 ≤ k := hE
  have kH : k ≤ 4 := e4
  have casesK : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases casesK with eqk|eqk|eqk
  · by_cases hev : ∃ A ∈ F, A.card = 7 ∧ x ∉ A
    · obtain ⟨A,hA,a7,xA⟩ := hev
      have c : enc A ∈ outerTwoSevenCandidates := by
        have p := elig 7 true true A hA a7 (nbase _ hA (Or.inr ⟨a7,xA⟩))
          (accept [] true true (by simp) (by simp))
        rwa [eqk] at p
      let a := enc A
      have cf := outerTwoSevenCert a c
      refine run [a] true true ?_ (by simp) (by simp) ?_
      · simpa [a] using mem_image_of_mem enc hA
      · exact ⟨_,_,by simpa only [eqk,List.cons_append,List.nil_append] using cf⟩
    have noInside (A : Finset V) (ha : A ∈ F) (a7 : A.card = 7) (xa : x ∉ A) :
        false = true := False.elim (hev ⟨A,ha,a7,xa⟩)
    by_cases hS : ∃ A ∈ F, A.card = 6 ∧ enc A ∉ outerTwoSpecialSixes
    · obtain ⟨A,hA,a6,hno⟩ := hS
      have c : enc A ∈ outerTwoSixCandidates := by
        have p := elig 6 true false A hA a6 (nbase _ hA (Or.inl (by omega)))
          (accept [] true false (by simp) noInside)
        rw [eqk] at p
        exact List.mem_filter.mpr ⟨p,by simp [hno]⟩
      let a := enc A
      have cf := outerTwoSixCert a c
      refine run [a] true false ?_ (by simp) noInside ?_
      · simpa [a] using mem_image_of_mem enc hA
      · exact ⟨_,_,by simpa only [eqk,List.cons_append,List.nil_append] using cf⟩
    have smallS (A : Finset V) (ha : A ∈ F) (a6 : A.card = 6) :
        enc A = 243 ∨ enc A = 252 := by
      have q : enc A ∈ outerTwoSpecialSixes := by by_contra h; exact hS ⟨A,ha,a6,h⟩
      simpa [outerTwoSpecialSixes] using q
    by_cases first : 243 ∈ F.image enc <;> by_cases second : 252 ∈ F.image enc
    · refine run [243,252] false false ?_ ?_ noInside ?_
      · intro a ha
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl <;> assumption
      · intro A hA h6
        simpa using smallS A hA h6
      · exact ⟨_,_,by simpa only [eqk,List.cons_append,List.nil_append] using outerTwoExactBoth⟩
    · refine run [243] false false ?_ ?_ noInside ?_
      · intro a ha
        have e : a = 243 := by simpa using ha
        exact e.symm ▸ first
      · intro A hA h6
        rcases smallS A hA h6 with e|e
        · simp [e]
        · exact False.elim (second (e ▸ mem_image_of_mem enc hA))
      · exact ⟨_,_,by simpa only [eqk,List.cons_append,List.nil_append] using outerTwoExactFirst⟩
    · refine run [252] false false ?_ ?_ noInside ?_
      · intro a ha
        have e : a = 252 := by simpa using ha
        exact e.symm ▸ second
      · intro A hA h6
        rcases smallS A hA h6 with e|e
        · exact False.elim (first (e ▸ mem_image_of_mem enc hA))
        · simp [e]
      · exact ⟨_,_,by simpa only [eqk,List.cons_append,List.nil_append] using outerTwoExactSecond⟩
    · refine run [] false false (by simp) ?_ noInside ?_
      · intro A hA h6
        rcases smallS A hA h6 with e|e
        · exact False.elim (first (e ▸ mem_image_of_mem enc hA))
        · exact False.elim (second (e ▸ mem_image_of_mem enc hA))
      · exact ⟨_,_,by simpa only [eqk,List.cons_append,List.nil_append] using outerTwoExactNone⟩
  · refine run [] true true (by simp) (by simp) (by simp) ?_
    exact ⟨_,_,by simpa only [eqk,List.nil_append] using outer3Cert⟩
  · refine run [] true true (by simp) (by simp) (by simp) ?_
    exact ⟨_,_,by simpa only [eqk,List.nil_append] using outer4Cert⟩

#print axioms cardinalityWeighted_nine_unique_octic_many_outer_sevens
end UnionClosedBoundary
