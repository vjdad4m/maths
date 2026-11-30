import CardinalityNineNoSexticClique

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

private theorem nine_anchored_rank_cap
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

/-- In the absence of a six-set, the number of triples is at most 28
and the number of quartics is at most 11. The first is the anchored
three-set intersection bound; the second forbids two-point overlap. -/
theorem nine_no_sextic_lower_rank_caps
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (noS : ∀ A ∈ F, A.card ≠ 6) :
    (F.filter (fun A => A.card = 3)).card ≤ 28 ∧
    (F.filter (fun A => A.card = 4)).card ≤ 11 := by
  constructor
  · refine nine_anchored_rank_cap F U hU hsub 3 0 28 64 noSixTripleOk ?_ ?_ noSixBoardLengths.1 noSixTriplesCert
    · simp [noSixTripleOk]
    · intro A ha B hb ar br c
      have bo := card_union_add_card_inter A B
      exact noS _ (hu _ ha _ hb) (by omega)
  · refine nine_anchored_rank_cap F U hU hsub 4 2 11 66 noSixQuarticOk ?_ ?_ noSixBoardLengths.2 noSixQuarticsCert
    · simp [noSixQuarticOk]
    · intro A ha B hb ar br c
      have bo := card_union_add_card_inter A B
      exact noS _ (hu _ ha _ hb) (by omega)

/-- An immediate high-rank certificate for the no-six-set region. -/
theorem cardinalityWeighted_nine_no_six_with_high_credit
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (noS : ∀ A ∈ F, A.card ≠ 6)
    (high : 439 ≤ 33*(F.filter (fun A => A.card = 7)).card + 55*(F.filter (fun A => A.card = 8)).card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  obtain ⟨a,b⟩ := nine_no_sextic_lower_rank_caps F U hU hsub hu noS
  apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
  omega

#print axioms nine_no_sextic_lower_rank_caps
#print axioms cardinalityWeighted_nine_no_six_with_high_credit
end UnionClosedBoundary
