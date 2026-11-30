import CardinalityNineOneSeptInnerSixesTables
import CardinalityNineSexticPairGeometry

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

private structure InnerSeptEncoding
    (U D X Y P : Finset V) (p j m : ℕ) where
  f : Finset V → ℕ
  lim : ∀ A, f A < 512
  rank : ∀ A ⊆ U, width (f A) = A.card
  surj : ∀ a < 512, ∃ A ⊆ U, f A = a
  join : ∀ A B, f (A ∪ B) = f A ||| f B
  inj : ∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B
  inter : ∀ A B, f (A ∩ B) = f A &&& f B
  d : f D = 127
  x : f X = rankMarkerMask 7 p j
  y : f Y = m
  next : f P ∈ rankTwoAnchorCodes 7 p j m

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
/-- With a unique seven-set and all sextics contained in it, the sextics
are encoded by their one-point deletions from that seven-set. The entire
case with two or more such sextics is covered. -/
theorem cardinalityWeighted_nine_one_seven_all_sixes_inside
    (F : Finset (Finset V)) (U D : Finset V)
    (htop : U ∈ F) (hU : U.card = 9) (hD : D ∈ F) (d7 : D.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (allSix : ∀ A ∈ F, A.card = 6 → A ⊆ D) (oneD : ∀ A ∈ F, A.card = 7 → A = D)
    (hOc : 2 ≤ (F.filter (fun A => A.card = 8)).card)
    (hS : 2 ≤ (F.filter (fun A => A.card = 6)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let X := U.filter (fun k => U.erase k ∈ F)
  let Y := D.filter (fun k => D.erase k ∈ F)
  let O := U \ D
  let p := (D ∩ X).card
  let j := (O ∩ X).card
  let x := ((D ∩ X) ∩ Y).card
  let y := ((D \ X) ∩ Y).card
  let m := innerSixMarker p x y
  let base := septNoSixHigh p j
  let Hi := innerSeptHigh p j x y
  have du := hsub _ hD
  have xu : X ⊆ U := filter_subset _ _
  have yd : Y ⊆ D := filter_subset _ _
  have yu := yd.trans du
  have o2 : O.card = 2 := by rw [card_sdiff_of_subset du,hU,d7]
  have p7 : p ≤ 7 := (card_le_card inter_subset_left).trans_eq d7
  have j2 : j ≤ 2 := (card_le_card inter_subset_left).trans_eq o2
  have n2 : 2 ≤ p+j := by
    have X2 : 2 ≤ X.card := (marked_octic_card F U hU hsub).symm ▸ hOc
    have e : (D ∩ X) ∪ (O ∩ X) = X := by
      ext z
      simp only [mem_union,mem_inter,O,mem_sdiff]
      constructor
      · rintro (a|a) <;> exact a.2
      · intro h
        by_cases n : z ∈ D
        · exact Or.inl ⟨n,h⟩
        · exact Or.inr ⟨⟨xu h,n⟩,h⟩
    have dis : Disjoint (D ∩ X) (O ∩ X) := Finset.disjoint_left.mpr
      (fun _ l r => (mem_sdiff.mp (mem_inter.mp r).1).2 (mem_inter.mp l).1)
    have w := card_union_of_disjoint dis
    rw [e] at w
    exact w ▸ X2
  have xle : x ≤ p := card_le_card inter_subset_left
  have yle : y ≤ 7-p := by
    have a := card_le_card (inter_subset_left : ((D \ X) ∩ Y) ⊆ D \ X)
    have e : D \ X = D \ (D ∩ X) := by ext z; simp
    have b : (D \ X).card = 7-p := by rw [e,card_sdiff_of_subset inter_subset_left,d7]
    exact a.trans_eq b
  have ycount : 2 ≤ x+y := by
    have cardY := deletion_markers_card F D
    change Y.card = _ at cardY
    have eqF : F.filter (fun A => A ⊆ D ∧ A.card+1 = D.card) = F.filter (fun A => A.card = 6) := by
      ext A
      constructor
      · intro r
        obtain ⟨ha,_,hl⟩ := mem_filter.mp r
        exact mem_filter.mpr ⟨ha,by omega⟩
      · intro r
        obtain ⟨ha,h6⟩ := mem_filter.mp r
        exact mem_filter.mpr ⟨ha,allSix _ ha h6,by omega⟩
    rw [eqF] at cardY
    have eq : ((D ∩ X) ∩ Y) ∪ ((D \ X) ∩ Y) = Y := by
      ext z
      simp only [mem_inter,mem_sdiff,mem_union]
      have a (hz : z ∈ Y) : z ∈ D := yd hz
      tauto
    have dis : Disjoint ((D ∩ X) ∩ Y) ((D \ X) ∩ Y) := Finset.disjoint_left.mpr
      (fun _ x y => (mem_sdiff.mp (mem_inter.mp y).1).2 (mem_inter.mp (mem_inter.mp x).1).2)
    have cc := card_union_of_disjoint dis
    rw [eq,cardY] at cc
    exact cc ▸ hS
  have zero0 : ((O ∩ X) ∩ Y).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hz).1).1).2 (yd (mem_inter.mp hz).2)
  have zero1 : ((O \ X) ∩ Y).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hz).1).1).2 (yd (mem_inter.mp hz).2)
  have label (P : Finset V) (pu : P ⊆ U) : Nonempty (InnerSeptEncoding U D X Y P p j m) := by
    obtain ⟨f,lim,rank,surj,join,inj,inter,d,c,fY,next⟩ :=
      encode_nine_seven_marked_two_anchors U D X Y P hU d7 du xu yu pu
    have fy : f Y = m := by
      change f Y = rankAnchorMask 7 p j x y ((O ∩ X) ∩ Y).card ((O \ X) ∩ Y).card at fY
      rw [zero0,zero1] at fY
      simpa [m,rankAnchorMask,innerSixMarker] using fY
    rw [fy] at next
    exact ⟨⟨f,lim,rank,surj,join,inj,inter,d,c,fy,next⟩⟩
  have layout {P : Finset V} (L : InnerSeptEncoding U D X Y P p j m) :
      (∀ v ∈ Hi, v ∈ F.image L.f) ∧
      (∀ A ∈ F, 6 ≤ A.card → L.f A ∈ Hi) := by
    have top : L.f U = 511 := widthTop _ (L.lim _) ((L.rank _ Subset.rfl).trans hU)
    have oct := encode_octic_masks_arbitrary F U X L.f hU hsub xu (fun _ => mem_filter)
      L.lim L.rank L.surj L.join L.inj L.inter
    rw [L.x] at oct
    have inside := encode_delete_one_region_masks F U D Y L.f du yd (fun _ => mem_filter)
      L.lim L.rank L.surj L.join L.inj L.inter
    rw [L.d,L.y] at inside
    refine ⟨?_,?_⟩
    · intro v hv
      simp only [Hi,innerSeptHigh,List.mem_append] at hv
      rcases hv with hv|hv
      · simp only [septNoSixHigh,List.mem_cons] at hv
        rcases hv with e|e|e
        · rw [e,← top]; exact mem_image_of_mem _ htop
        · rw [e,← L.d]; exact mem_image_of_mem _ hD
        · obtain ⟨A,hA,rfl⟩ := mem_image.mp ((oct v).mp e)
          exact mem_image_of_mem _ (mem_filter.mp hA).1
      · obtain ⟨A,hA,rfl⟩ := mem_image.mp ((inside v).mp hv)
        exact mem_image_of_mem _ (mem_filter.mp hA).1
    · intro A hA h6
      have cap := (card_le_card (hsub _ hA)).trans_eq hU
      rcases (show A.card = 6 ∨ A.card = 7 ∨ A.card = 8 ∨ A.card = 9 by omega) with r|r|r|r
      · have e := (inside (L.f A)).mpr (mem_image_of_mem L.f
          (mem_filter.mpr ⟨hA,allSix _ hA r,by omega⟩))
        simp [Hi,innerSeptHigh,m,e]
      · rw [oneD _ hA r,L.d]
        simp [Hi,innerSeptHigh,septNoSixHigh]
      · have a := (oct (L.f A)).mpr (mem_image_of_mem L.f (mem_filter.mpr ⟨hA,r⟩))
        simp [Hi,innerSeptHigh,septNoSixHigh,a]
      · have e := widthTop _ (L.lim _) ((L.rank _ (hsub _ hA)).trans r)
        simp [Hi,innerSeptHigh,septNoSixHigh,e]
  have accept {P : Finset V} (L : InnerSeptEncoding U D X Y P p j m)
      (H : List ℕ) (fives : Option (List ℕ))
      (inc : ∀ v ∈ Hi, v ∈ H)
      (pentics : ∀ A ∈ F, A.card = 5 → (fives.map (·.contains (L.f A))).getD true = true) :
      ∀ A ∈ F, oneSeptSexticAllow H false fives (L.f A) = true := by
    intro A hA
    have r := L.rank _ (hsub _ hA)
    by_cases hi : 6 ≤ A.card
    · have v := inc _ ((layout L).2 _ hA hi)
      simp [oneSeptSexticAllow,v]
    by_cases h5 : A.card = 5
    · rw [oneSeptSexticAllow,r,h5,pentics _ hA h5]
      simp
    · simp [oneSeptSexticAllow,r,show A.card ≤ 5 by omega,h5]
  have solve {P : Finset V} (L : InnerSeptEncoding U D X Y P p j m)
      (H : List ℕ) (good : ℕ → Bool) (known : ∀ v ∈ H, v ∈ F.image L.f)
      (ha : ∀ A ∈ F, good (L.f A) = true) {q : ℕ} {G : List (List ℕ)}
      (cert : profileCertificate H good true q G) :
      ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
        ∑ A ∈ F.filter (fun A => i ∈ A), A.card :=
    profileCertificate_sound F U L.f hsub hu hmin L.lim L.rank L.surj L.join L.inj H good true q G
      ha (by simp) (fun v hv => known _ (List.mem_toFinset.mp hv)) cert
  obtain ⟨table,checks⟩ := checked_inner_sept p j p7 j2 n2
  let b := table x y
  obtain ⟨core,shape,extra⟩ := checks x (List.mem_range.mpr (by omega)) y
    (List.mem_range.mpr (by omega)) ycount
  obtain ⟨L⟩ := label ∅ (empty_subset _)
  by_cases good : ∀ A ∈ F, A.card = 5 → (b.fives.map (·.contains (L.f A))).getD true = true
  · exact solve L Hi _ (layout L).1 (accept L Hi _ (fun _ h => h) good) core
  push Not at good
  obtain ⟨P,hP,p5,nf⟩ := good
  obtain ⟨M⟩ := label P (hsub _ hP)
  have neq : (b.fives.map (·.contains (M.f P))).getD true ≠ true := by
    rcases shape with r|r|r
    · rw [r] at nf
      exact False.elim (nf rfl)
    · rw [r]
      simp
    · rw [r] at nf ⊢
      intro h
      have cap : M.f P = (127 ^^^ m) := by simpa using h
      have eq {A : Finset V} (K : InnerSeptEncoding U D X Y A p j m) :
          K.f (D \ Y) = 127 ^^^ m := by
        have z : K.f ∅ = 0 := widthZero _ (K.lim _) (K.rank _ (empty_subset _))
        rw [encoded_difference_xor D Y K.f yd z K.join K.inter,K.d,K.y]
      have e : P = D \ Y := M.inj _ (hsub _ hP) _ (sdiff_subset.trans du) (cap.trans (eq M).symm)
      exact nf (by simp [e,eq L,m])
  have pp : M.f P ∈ innerSeptPentics p j x y := by
    apply List.mem_filter.mpr
    refine ⟨M.next,?_⟩
    have cmp : genericCompatible Hi (oneSeptSexticAllow Hi false none) (M.f P) 0 = true := by
      apply List.all_eq_true.mpr
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · simpa using accept M Hi none (fun _ h => h) (by simp) _ hP
      · obtain ⟨A,hA,rfl⟩ := mem_image.mp ((layout M).1 _ hv)
        simpa [← M.join] using accept M Hi none (fun _ h => h) (by simp) _ (hu _ hP _ hA)
    rw [(M.rank _ (hsub _ hP)).trans p5]
    simpa only [beq_self_eq_true,Bool.true_and] using cmp
  have c := (extra (M.f P) pp).resolve_left neq
  let J := M.f P :: Hi
  have jk (v : ℕ) (hv : v ∈ J) : v ∈ F.image M.f := by
    rcases List.mem_cons.mp hv with e|e
    · rw [e]; exact mem_image_of_mem _ hP
    · exact (layout M).1 _ e
  exact solve M J _ jk (accept M J none (fun _ => List.mem_cons_of_mem _) (by simp)) c

#print axioms cardinalityWeighted_nine_one_seven_all_sixes_inside
end UnionClosedBoundary
