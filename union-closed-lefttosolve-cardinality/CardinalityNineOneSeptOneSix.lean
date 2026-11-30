import CardinalityNineOneSeptOneSixTables
import CardinalityNineSexticPairGeometry

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

private structure OneSeptSixEncoding
    (U D X S P : Finset V) (p j a : ℕ) where
  f : Finset V → ℕ
  lim : ∀ A, f A < 512
  rank : ∀ A ⊆ U, width (f A) = A.card
  surj : ∀ b < 512, ∃ A ⊆ U, f A = b
  join : ∀ A B, f (A ∪ B) = f A ||| f B
  inj : ∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B
  inter : ∀ A B, f (A ∩ B) = f A &&& f B
  d : f D = 127
  x : f X = rankMarkerMask 7 p j
  s : f S = a
  next : f P ∈ rankTwoAnchorCodes 7 p j a

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
/-- The nine-point case with multiple octics, exactly one seven-set and
exactly one sextic. An optional pentic anchor is normalized within eight
fixed regions without changing any of the named large sets. -/
theorem cardinalityWeighted_nine_multiple_octics_one_seven_one_six
    (F : Finset (Finset V)) (U D S : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (hD : D ∈ F) (d7 : D.card = 7)
    (hS : S ∈ F) (s6 : S.card = 6)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (oneS : ∀ A ∈ F, A.card = 6 → A = S) (oneD : ∀ A ∈ F, A.card = 7 → A = D)
    (hOc : 2 ≤ (F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let X := U.filter (fun k => U.erase k ∈ F)
  let O := U \ D
  let p := (D ∩ X).card
  let j := (O ∩ X).card
  let a₀ := ((D ∩ X) ∩ S).card
  let a₁ := ((D \ X) ∩ S).card
  let a₂ := ((O ∩ X) ∩ S).card
  let a₃ := ((O \ X) ∩ S).card
  let a := rankAnchorMask 7 p j a₀ a₁ a₂ a₃
  let base := septNoSixHigh p j
  let Hi := oneSeptSexticHigh p j a
  have du := hsub _ hD
  have su := hsub _ hS
  have xu : X ⊆ U := filter_subset _ _
  have o2 : O.card = 2 := by rw [card_sdiff_of_subset du,hU,d7]
  have p7 : p ≤ 7 := (card_le_card inter_subset_left).trans_eq d7
  have j2 : j ≤ 2 := (card_le_card inter_subset_left).trans_eq o2
  have n2 : 2 ≤ p+j := by
    have X2 : 2 ≤ X.card := (marked_octic_card F U hU hsub).symm ▸ hOc
    have e : (D ∩ X) ∪ (O ∩ X) = X := by
      ext y
      simp only [mem_union,mem_inter,O,mem_sdiff]
      constructor
      · rintro (h|h) <;> exact h.2
      · intro h
        by_cases n : y ∈ D
        · exact Or.inl ⟨n,h⟩
        · exact Or.inr ⟨⟨xu h,n⟩,h⟩
    have dis : Disjoint (D ∩ X) (O ∩ X) := Finset.disjoint_left.mpr
      (fun _ l r => (mem_sdiff.mp (mem_inter.mp r).1).2 (mem_inter.mp l).1)
    have w := card_union_of_disjoint dis
    rw [e] at w
    exact w ▸ X2
  have label (P : Finset V) (pu : P ⊆ U) : Nonempty (OneSeptSixEncoding U D X S P p j a) := by
    obtain ⟨f,lim,rank,surj,join,inj,inter,d,x,s,next⟩ :=
      encode_nine_seven_marked_two_anchors U D X S P hU d7 du xu su pu
    have sf : f S = a := s
    rw [sf] at next
    exact ⟨⟨f,lim,rank,surj,join,inj,inter,d,x,sf,next⟩⟩
  have hPrefix : a ∈ allPrefixCodes [(0,p),(p,7-p),(7,j),(7+j,2-j)] := by
    have b0 : a₀ ≤ p := card_le_card inter_subset_left
    have b1 : a₁ ≤ 7-p := by
      have r := card_le_card (inter_subset_left : (D \ X) ∩ S ⊆ D \ X)
      have e : D \ X = D \ (D ∩ X) := by ext x; simp
      have b : (D \ X).card = 7-p := by rw [e,card_sdiff_of_subset inter_subset_left,d7]
      exact r.trans_eq b
    have b2 : a₂ ≤ j := card_le_card inter_subset_left
    have b3 : a₃ ≤ 2-j := by
      have r := card_le_card (inter_subset_left : (O \ X) ∩ S ⊆ O \ X)
      have e : O \ X = O \ (O ∩ X) := by ext x; simp
      have b : (O \ X).card = 2-j := by rw [e,card_sdiff_of_subset inter_subset_left,o2]
      exact r.trans_eq b
    let h₃ := ((2^a₃-1) <<< (7+j)) ||| 0
    let h₂ := ((2^a₂-1) <<< 7) ||| h₃
    let h₁ := ((2^a₁-1) <<< p) ||| h₂
    have r₃ : h₃ ∈ allPrefixCodes [(7+j,2-j)] :=
      prefix_code_mem (lo := 7+j) (xs := []) (c := 0) b3 (by simp [allPrefixCodes])
    have r₂ : h₂ ∈ allPrefixCodes [(7,j),(7+j,2-j)] :=
      prefix_code_mem (lo := 7) b2 r₃
    have r₁ : h₁ ∈ allPrefixCodes [(p,7-p),(7,j),(7+j,2-j)] :=
      prefix_code_mem (lo := p) b1 r₂
    have r : (((2^a₀-1) <<< 0) ||| h₁) ∈ allPrefixCodes [(0,p),(p,7-p),(7,j),(7+j,2-j)] :=
      prefix_code_mem (lo := 0) b0 r₁
    simpa only [a,h₁,h₂,h₃,rankAnchorMask,Nat.shiftLeft_zero,Nat.or_zero,Nat.or_assoc] using r
  have layout {P : Finset V} (L : OneSeptSixEncoding U D X S P p j a) :
      (∀ v ∈ base, v ∈ F.image L.f) ∧
      (∀ A ∈ F, 7 ≤ A.card → L.f A ∈ base) := by
    have top : L.f U = 511 := widthTop _ (L.lim _) ((L.rank _ Subset.rfl).trans hU)
    have oct := encode_octic_masks_arbitrary F U X L.f hU hsub xu (fun _ => mem_filter)
      L.lim L.rank L.surj L.join L.inj L.inter
    rw [L.x] at oct
    refine ⟨?_,?_⟩
    · intro v hv
      simp only [base,septNoSixHigh,List.mem_cons] at hv
      rcases hv with e|e|e
      · rw [e,← top]; exact mem_image_of_mem _ htop
      · rw [e,← L.d]; exact mem_image_of_mem _ hD
      · obtain ⟨A,hA,rfl⟩ := mem_image.mp ((oct v).mp e)
        exact mem_image_of_mem _ (mem_filter.mp hA).1
    · intro A hA h7
      have cap := (card_le_card (hsub _ hA)).trans_eq hU
      rcases (show A.card = 7 ∨ A.card = 8 ∨ A.card = 9 by omega) with r|r|r
      · rw [oneD _ hA r,L.d]
        simp [base,septNoSixHigh]
      · have m := (oct (L.f A)).mpr (mem_image_of_mem L.f (mem_filter.mpr ⟨hA,r⟩))
        simp [base,septNoSixHigh,m]
      · have eq := widthTop _ (L.lim _) ((L.rank _ (hsub _ hA)).trans r)
        simp [base,septNoSixHigh,eq]
  have accept {P : Finset V} (L : OneSeptSixEncoding U D X S P p j a)
      (H : List ℕ) (more : Bool) (fives : Option (List ℕ))
      (baseH : ∀ v ∈ base, v ∈ H) (sixH : more = true ∨ a ∈ H)
      (pentics : ∀ A ∈ F, A.card = 5 → (fives.map (·.contains (L.f A))).getD true = true) :
      ∀ A ∈ F, oneSeptSexticAllow H more fives (L.f A) = true := by
    intro A hA
    have r := L.rank _ (hsub _ hA)
    by_cases hi : 7 ≤ A.card
    · have m := baseH _ ((layout L).2 _ hA hi)
      simp [oneSeptSexticAllow,m]
    by_cases h6 : A.card = 6
    · rcases sixH with hh|hh
      · simp [oneSeptSexticAllow,r,h6,hh]
      · have e := oneS _ hA h6
        simp [oneSeptSexticAllow,e,L.s,hh]
    by_cases h5 : A.card = 5
    · rw [oneSeptSexticAllow,r,h5,pentics _ hA h5]
      simp
    · simp [oneSeptSexticAllow,r,show A.card ≤ 5 by omega,h5]
  have compatible {P : Finset V} (L : OneSeptSixEncoding U D X S P p j a)
      (H : List ℕ) (allowed : ℕ → Bool) (known : ∀ v ∈ H, v ∈ F.image L.f)
      (ok : ∀ A ∈ F, allowed (L.f A) = true)
      (A : Finset V) (hA : A ∈ F) :
      genericCompatible H allowed (L.f A) 0 = true := by
    apply List.all_eq_true.mpr
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · simpa using ok _ hA
    · obtain ⟨B,hB,rfl⟩ := mem_image.mp (known _ hv)
      simpa [← L.join] using ok _ (hu _ hA _ hB)
  have known {P : Finset V} (L : OneSeptSixEncoding U D X S P p j a)
      (v : ℕ) (hv : v ∈ Hi) : v ∈ F.image L.f := by
    rcases List.mem_cons.mp hv with e|e
    · exact mem_image.mpr ⟨S,hS,L.s.trans e.symm⟩
    · exact (layout L).1 _ e
  have solve {P : Finset V} (L : OneSeptSixEncoding U D X S P p j a)
      (H : List ℕ) (good : ℕ → Bool)
      (hk : ∀ v ∈ H, v ∈ F.image L.f) (ha : ∀ A ∈ F, good (L.f A) = true)
      {q : ℕ} {G : List (List ℕ)} (cert : profileCertificate H good true q G) :
      ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => i ∈ A), A.card :=
    profileCertificate_sound F U L.f hsub hu hmin L.lim L.rank L.surj L.join L.inj H good true q G
      ha (by simp) (fun v hv => hk _ (List.mem_toFinset.mp hv)) cert
  obtain ⟨L⟩ := label ∅ (empty_subset _)
  have ab : a ∈ firstSexticAnchors p j := by
    apply List.mem_filter.mpr
    refine ⟨hPrefix,?_⟩
    have g := compatible L base (oneSeptSexticAllow base true none) (layout L).1
      (accept L base true none (fun _ h => h) (Or.inl rfl) (by simp)) S hS
    rw [L.s] at g
    have ha : width a = 6 := (congrArg width L.s.symm).trans ((L.rank _ su).trans s6)
    simp [ha,base] at g ⊢
    exact g
  obtain ⟨T,hT⟩ := checked_sept_sextic p j p7 j2 n2
  let data := T a
  obtain ⟨core,shape,extend⟩ := hT a ab
  by_cases good : ∀ A ∈ F, A.card = 5 → (data.fives.map (·.contains (L.f A))).getD true = true
  · exact solve L Hi _ (known L) (accept L Hi data.more data.fives
      (fun _ h => List.mem_cons_of_mem _ h) (Or.inr (List.mem_cons_self ..)) good) core
  push Not at good
  obtain ⟨P,hP,p5,nf⟩ := good
  obtain ⟨M⟩ := label P (hsub _ hP)
  have neq : (data.fives.map (·.contains (M.f P))).getD true ≠ true := by
    rcases shape with shape|shape|shape
    · rw [shape] at nf
      exact False.elim (nf rfl)
    · rw [shape]
      simp
    · rw [shape] at nf ⊢
      intro h
      have cap : M.f P = (127 &&& a) := by simpa using h
      have Pds : P = D ∩ S := M.inj _ (hsub _ hP) _ (inter_subset_left.trans du) (by
        rw [M.inter,M.d,M.s]
        exact cap)
      apply nf
      simp [Pds,L.inter,L.d,L.s]
  have mp : M.f P ∈ nextPenticAnchors p j a := by
    apply List.mem_filter.mpr
    refine ⟨M.next,?_⟩
    have g := compatible M Hi (oneSeptSexticAllow Hi false none) (known M)
      (accept M Hi false none (fun _ h => List.mem_cons_of_mem _ h)
        (Or.inr (List.mem_cons_self ..)) (by simp)) P hP
    have w := (M.rank _ (hsub _ hP)).trans p5
    simp [w,Hi] at g ⊢
    exact g
  have cert := (extend (M.f P) mp).resolve_left neq
  let J := M.f P :: Hi
  have jK (v : ℕ) (hv : v ∈ J) : v ∈ F.image M.f := by
    rcases List.mem_cons.mp hv with e|e
    · rw [e]; exact mem_image_of_mem _ hP
    · exact known _ _ e
  exact solve M J _ jK (accept M J false none
    (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by simp)) cert

#print axioms cardinalityWeighted_nine_multiple_octics_one_seven_one_six
end UnionClosedBoundary
