import CardinalityNineOneSexticRankBoards
import CardinalityNineNoSexticCounts

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

private theorem nine_one_sextic_anchored_rank_cap
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (r no bound fuel : ℕ) (ok : ℕ → ℕ → Bool)
    (hd : ∀ a b, width (a &&& b) ≠ no → ok a b = true)
    (compat : ∀ A ∈ F, ∀ B ∈ F, A.card = r → B.card = r → (A ∩ B).card ≠ no)
    (hLen : (anchoredRankBoard r (2^r-1) ok).length ≤ fuel)
    (cert : searchPairedClique ok fuel bound (anchoredRankBoard r (2^r-1) ok) = false) :
    (F.filter (fun A => A.card = r)).card ≤ bound := by
  classical
  let H := F.filter (fun A => A.card = r)
  by_contra! h
  change bound < H.card at h
  obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < H.card)
  obtain ⟨ha,ar⟩ := mem_filter.mp hA
  obtain ⟨f,lim,rank,_,_,inj,inter,one,_,_⟩ :=
    encode_nine_rank_and_marker_anchor U A (∅ : Finset V) (∅ : Finset V)
      hU (hsub _ ha) (empty_subset _) (empty_subset _)
  have af : f A = 2^r-1 := by rwa [ar] at one
  let K := (H.erase A).image f
  have co : K.card = H.card-1 := by
    unfold K
    rw [card_image_of_injOn fun B hb C hc e =>
      inj _ (hsub _ (mem_filter.mp (mem_erase.mp hb).2).1)
        _ (hsub _ (mem_filter.mp (mem_erase.mp hc).2).1) e, card_erase_of_mem hA]
  have good (A B : Finset V) (ha : A ∈ H) (hb : B ∈ H) : ok (f A) (f B) = true := by
    obtain ⟨fa,hra⟩ := mem_filter.mp ha
    obtain ⟨fb,hrb⟩ := mem_filter.mp hb
    apply hd
    rw [← inter,rank _ (inter_subset_left.trans (hsub _ fa))]
    exact compat _ fa _ fb hra hrb
  have on (b : ℕ) (hb : b ∈ K) : b ∈ anchoredRankBoard r (2^r-1) ok := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    obtain ⟨nb,hB⟩ := mem_erase.mp hB
    obtain ⟨fb,hr⟩ := mem_filter.mp hB
    have bf : f B ≠ 2^r-1 := fun e => nb (inj _ (hsub _ fb) _ (hsub _ ha) (e.trans af.symm))
    have g := good _ _ hA hB
    rw [af] at g
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (lim _),by simp [rank _ (hsub _ fb),hr,bf,g]⟩
  have C : ∀ b ∈ K, ∀ c ∈ K, b ≠ c → ok b c = true := by
    intro b hb c hc _
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hc
    exact good _ _ (mem_erase.mp hB).2 (mem_erase.mp hD).2
  have s := searchPairedClique_complete ok fuel bound _ hLen K on (by omega) C
  exact Bool.noConfusion (cert.symm.trans s)

/-- With a unique six-set S, a rank-r pair generating S imposes a known
finite compatibility graph on every other set of the same rank. -/
private theorem nine_rank_pair_generates_unique_six
    (F : Finset (Finset V)) (U S A B : Finset V) (r la lb bound fuel : ℕ)
    (hU : U.card = 9) (hsub : ∀ C ∈ F, C ⊆ U) (hu : ∀ C ∈ F, ∀ D ∈ F, C ∪ D ∈ F)
    (s6 : S.card = 6) (uniq : ∀ C ∈ F, C.card = 6 → C = S)
    (aF : A ∈ F) (bF : B ∈ F) (ar : A.card = r) (br : B.card = r)
    (ab : A ≠ B) (abS : A ∪ B = S)
    (lA : la = 2^r-1) (lB : lb = rankMarkerMask r (2*r-6) (6-r)) (lS : la ||| lb = 63)
    (hLen : (oneSexticRankBoard r la lb).length ≤ fuel)
    (cert : searchPairedClique oneSexticUnionOk fuel bound (oneSexticRankBoard r la lb) = false) :
    (F.filter (fun C => C.card = r)).card ≤ bound+1 := by
  classical
  let H := F.filter (fun C => C.card = r)
  have aH : A ∈ H := mem_filter.mpr ⟨aF,ar⟩
  have bH : B ∈ H := mem_filter.mpr ⟨bF,br⟩
  have aU := hsub _ aF
  have bU := hsub _ bF
  have c : (A ∩ B).card = 2*r-6 := by
    have f := card_union_add_card_inter A B
    rw [abS,s6,ar,br] at f
    omega
  have cp : ((U \ A) ∩ B).card = 6-r := by
    have eq : (U \ A) ∩ B = B \ (A ∩ B) := by ext x; simp only [mem_sdiff,mem_inter]; grind
    rw [eq,card_sdiff_of_subset inter_subset_right,br,c]
    have f := card_union_add_card_inter A B
    rw [abS,s6,ar,br] at f
    omega
  obtain ⟨f,lim,rank,_,join,inj,_,fa,fb,_⟩ :=
    encode_nine_rank_and_marker_anchor U A B (∅ : Finset V)
      hU aU bU (empty_subset _)
  have aCode : f A = la := by rwa [ar,← lA] at fa
  have bCode : f B = lb := by rwa [ar,c,cp,← lB] at fb
  have sCode : f S = 63 := by rw [← abS,join,aCode,bCode,lS]
  have comp (C : Finset V) (cF : C ∈ F) (D : Finset V) (dF : D ∈ F) :
      oneSexticUnionOk (f C) (f D) = true := by
    unfold oneSexticUnionOk
    rw [← join,rank _ (hsub _ (hu _ cF _ dF))]
    by_cases h₆ : (C ∪ D).card = 6
    · simp [uniq _ (hu _ cF _ dF) h₆,sCode]
    · simp [h₆]
  let K := ((H.erase A).erase B).image f
  have cK : K.card = H.card-2 := by
    unfold K
    rw [card_image_of_injOn (fun C hc D hd e =>
      inj _ (hsub _ (mem_filter.mp (mem_erase.mp (mem_erase.mp hc).2).2).1)
        _ (hsub _ (mem_filter.mp (mem_erase.mp (mem_erase.mp hd).2).2).1) e),
      card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ab,bH⟩),card_erase_of_mem aH]
    omega
  by_contra! h
  change bound+1 < H.card at h
  have on (x : ℕ) (hx : x ∈ K) : x ∈ oneSexticRankBoard r la lb := by
    obtain ⟨C,cM,rfl⟩ := mem_image.mp hx
    obtain ⟨cb,cM⟩ := mem_erase.mp cM
    obtain ⟨ca,cH⟩ := mem_erase.mp cM
    obtain ⟨cF,cr⟩ := mem_filter.mp cH
    have nA : f C ≠ la := fun h => ca (inj _ (hsub _ cF) _ aU (h.trans aCode.symm))
    have nB : f C ≠ lb := fun h => cb (inj _ (hsub _ cF) _ bU (h.trans bCode.symm))
    have cA := comp _ aF _ cF
    have cB := comp _ bF _ cF
    rw [aCode] at cA
    rw [bCode] at cB
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (lim _),by simp [rank _ (hsub _ cF),cr,nA,nB,cA,cB]⟩
  have ck (a : ℕ) (ha : a ∈ K) (b : ℕ) (hb : b ∈ K) (_ : a ≠ b) :
      oneSexticUnionOk a b = true := by
    obtain ⟨C,cM,rfl⟩ := mem_image.mp ha
    obtain ⟨D,dM,rfl⟩ := mem_image.mp hb
    exact comp _ (mem_filter.mp (mem_erase.mp (mem_erase.mp cM).2).2).1
      _ (mem_filter.mp (mem_erase.mp (mem_erase.mp dM).2).2).1
  have q := searchPairedClique_complete oneSexticUnionOk fuel bound _ hLen K on (by omega) ck
  exact Bool.noConfusion (cert.symm.trans q)

theorem nine_one_sextic_quartics_at_most_twenty_one
    (F : Finset (Finset V)) (U S : Finset V) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (s6 : S.card = 6) (uniq : ∀ A ∈ F, A.card = 6 → A = S) :
    (F.filter (fun A => A.card = 4)).card ≤ 21 := by
  by_cases yes : ∃ A ∈ F, ∃ B ∈ F, A.card = 4 ∧ B.card = 4 ∧ (A ∪ B).card = 6
  · obtain ⟨A,aF,B,bF,a4,b4,u6⟩ := yes
    refine nine_rank_pair_generates_unique_six F U S A B 4 15 51 20 43 hU hsub hu s6 uniq
      aF bF a4 b4 ?_ (uniq _ (hu _ aF _ bF) u6) (by decide) (by decide) (by decide)
      oneSexticRankLengths.2 oneSexticQuarticsCert
    rintro rfl
    rw [union_self] at u6
    omega
  have c := nine_one_sextic_anchored_rank_cap F U hU hsub 4 2 11 66 noSixQuarticOk (by simp [noSixQuarticOk])
    (fun A aF B bF a4 b4 e =>
      yes ⟨A,aF,B,bF,a4,b4,by have n := card_union_add_card_inter A B; omega⟩)
    noSixBoardLengths.2 noSixQuarticsCert
  omega

theorem nine_one_sextic_many_triples_intersect
    (F : Finset (Finset V)) (U S : Finset V) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (s6 : S.card = 6) (uniq : ∀ A ∈ F, A.card = 6 → A = S)
    (large : 21 ≤ (F.filter (fun A => A.card = 3)).card) :
    ∀ A ∈ F, ∀ B ∈ F, A.card = 3 → B.card = 3 → (A ∩ B).Nonempty := by
  intro A aF B bF a3 b3
  by_contra! h
  have e := card_eq_zero.mpr h
  have u6 : (A ∪ B).card = 6 := by
    have n := card_union_add_card_inter A B
    omega
  have z := nine_rank_pair_generates_unique_six F U S A B 3 7 56 19 45 hU hsub hu s6 uniq aF bF
    a3 b3 (by rintro rfl; rw [union_self] at u6; omega) (uniq _ (hu _ aF _ bF) u6)
    (by decide) (by decide) (by decide) oneSexticRankLengths.1 oneSexticTriplesCert
  omega

#print axioms nine_one_sextic_quartics_at_most_twenty_one
#print axioms nine_one_sextic_many_triples_intersect
end UnionClosedBoundary
