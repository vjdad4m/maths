import CardinalityNineMarkedOcticMap
import CardinalityNineOneSexticTables

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 10000 in
/-- Nine-point families with multiple octics, one sextic and no seven-set.
Only the two counts of octic omissions inside and outside the sextic
matter for the rank-five certificate. -/
theorem cardinalityWeighted_nine_multiple_octics_one_six_no_seven
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (hD : D ∈ F) (d6 : D.card = 6)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hn7 : ∀ A ∈ F, A.card ≠ 7) (hSix : ∀ A ∈ F, A.card = 6 → A = D)
    (hO : 2 ≤ (F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let X := U.filter (fun i => U.erase i ∈ F)
  let O := U \ D
  let p := (D ∩ X).card
  let j := (O ∩ X).card
  have dx := hsub _ hD
  have xsub : X ⊆ U := filter_subset _ _
  have r3 : O.card = 3 := by rw [card_sdiff_of_subset dx,hU,d6]
  have hp : p ≤ 6 := (card_le_card inter_subset_left).trans_eq d6
  have hj : j ≤ 3 := (card_le_card inter_subset_left).trans_eq r3
  have hX (i : V) : i ∈ X ↔ i ∈ U ∧ U.erase i ∈ F := mem_filter
  have bigX : 2 ≤ X.card := by
    have inc : F.filter (fun A => A.card = 8) ⊆ X.image (U.erase ·) := by
      intro A hA
      obtain ⟨ha,a8⟩ := mem_filter.mp hA
      have w := card_sdiff_of_subset (hsub _ ha)
      rw [hU,a8] at w
      obtain ⟨i,hi⟩ := card_eq_one.mp w
      have iu : i ∈ U := (mem_sdiff.mp (hi.symm ▸ mem_singleton_self _)).1
      have e : U.erase i = A := by
        have e' : U.erase i = U \ {i} := by ext z; simp [and_comm]
        rw [e',← hi,Finset.sdiff_sdiff_eq_self (hsub _ ha)]
      exact mem_image.mpr ⟨i,(hX _).mpr ⟨iu,e.symm ▸ ha⟩,e⟩
    exact hO.trans ((card_le_card inc).trans card_image_le)
  have pjs : p+j = X.card := by
    have eq : (D ∩ X) ∪ (O ∩ X) = X := by
      ext z
      simp only [mem_union,mem_inter,O,mem_sdiff]
      constructor
      · rintro (e|e) <;> exact e.2
      · intro x
        by_cases q : z ∈ D
        · exact Or.inl ⟨q,x⟩
        · exact Or.inr ⟨⟨xsub x,q⟩,x⟩
    have dis : Disjoint (D ∩ X) (O ∩ X) := Finset.disjoint_left.mpr
      (fun _ h₁ h₂ => (mem_sdiff.mp (mem_inter.mp h₂).1).2 (mem_inter.mp h₁).1)
    have cnt := card_union_of_disjoint dis
    rw [eq] at cnt
    exact cnt.symm
  have n2 : 2 ≤ p+j := pjs.symm ▸ bigX
  obtain ⟨f,lim,rank,surj,join,inj,inter,eD,eX⟩ := encode_nine_sextic_markings U D X hU d6 dx xsub
  have eU : f U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have eO := encode_marked_octic_masks F U X f p j hU hsub xsub hp hj eX hX lim rank surj join inj inter
  let H := sexticHigh p j
  have present (a : ℕ) (ha : a ∈ H) : a ∈ F.image f := by
    simp only [H,sexticHigh,List.mem_cons] at ha
    rcases ha with aU|aD|aO
    · rw [aU,← eU]; exact mem_image_of_mem _ htop
    · rw [aD,← eD]; exact mem_image_of_mem _ hD
    · obtain ⟨A,hA,rfl⟩ := mem_image.mp ((eO a).mp aO)
      exact mem_image_of_mem _ (mem_filter.mp hA).1
  have high (A : Finset V) (hA : A ∈ F) (ha : 6 ≤ A.card) : f A ∈ H := by
    have s := card_le_card (hsub _ hA)
    rw [hU] at s
    have n := hn7 _ hA
    rcases (show A.card = 6 ∨ A.card = 8 ∨ A.card = 9 by omega) with r|r|r
    · rw [hSix _ hA r,eD]
      simp [H,sexticHigh]
    · have m := (eO (f A)).mpr (mem_image_of_mem f (mem_filter.mpr ⟨hA,r⟩))
      simp [H,sexticHigh,m]
    · have e := widthTop _ (lim A) ((rank _ (hsub _ hA)).trans r)
      simp [H,sexticHigh,e]
  have allow (M : List ℕ) (pentics : Option (List ℕ))
      (incl : ∀ a ∈ H, a ∈ M)
      (pen : ∀ A ∈ F, A.card = 5 → (pentics.map (·.contains (f A))).getD true = true) :
      ∀ A ∈ F, sexticAllowed M pentics (f A) = true := by
    intro A hA
    have r := rank _ (hsub _ hA)
    by_cases highRank : 6 ≤ A.card
    · have seen := incl _ (high A hA highRank)
      simp [sexticAllowed,seen]
    by_cases r5 : A.card = 5
    · rw [sexticAllowed,r,r5,pen _ hA r5]
      simp
    · simp [sexticAllowed,r,r5,show A.card ≤ 5 by omega]
  have solve (M : List ℕ) (pentics : Option (List ℕ)) (q : ℕ) (L : List (List ℕ))
      (present : ∀ a ∈ M, a ∈ F.image f)
      (allowed : ∀ A ∈ F, sexticAllowed M pentics (f A) = true)
      (cert : profileCertificate M (sexticAllowed M pentics) true q L) :
      ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => i ∈ A), A.card :=
    profileCertificate_sound F U f hsub hu hmin lim rank surj join inj M (sexticAllowed M pentics) true q L
      allowed (by simp) (fun a ha => present _ (List.mem_toFinset.mp ha)) cert
  obtain ⟨board,main,extra⟩ := checked_one_sextic_board p j hp hj n2
  by_cases keep : ∀ A ∈ F, A.card = 5 → (board.pentics.map (·.contains (f A))).getD true = true
  · exact solve H board.pentics _ _ present (allow H _ (fun _ h => h) keep) main
  push Not at keep
  obtain ⟨A,hA,a5,na⟩ := keep
  let a := f A
  have eligible : a ∈ sexticPentics p j := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (lim _),?_⟩
    have cmp : genericCompatible H (sexticAllowed H none) a 0 = true := by
      apply List.all_eq_true.mpr
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · simpa using allow H none (fun _ h => h) (by simp) A hA
      · obtain ⟨B,hB,rfl⟩ := mem_image.mp (present _ hb)
        simpa [a,← join] using allow H none (fun _ h => h) (by simp) _ (hu _ hA _ hB)
    simp [a,rank _ (hsub _ hA),a5]
    exact cmp
  have c := (extra a eligible).resolve_left na
  let M := a :: H
  have known (b : ℕ) (hb : b ∈ M) : b ∈ F.image f := by
    rcases List.mem_cons.mp hb with h|h
    · rw [h]; exact mem_image_of_mem _ hA
    · exact present _ h
  exact solve M none _ _ known (allow M none (fun _ => List.mem_cons_of_mem _) (by simp)) c

#print axioms cardinalityWeighted_nine_multiple_octics_one_six_no_seven
end UnionClosedBoundary
