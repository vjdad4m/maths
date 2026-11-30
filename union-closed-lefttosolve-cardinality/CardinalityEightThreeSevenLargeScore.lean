import CardinalityEightE3ScoreBoard
import CardinalityEightEncodeThreeSeven
import CardinalityEightThreeSexticNumericBridge

namespace UnionClosedBoundary
open Finset EightOneSeven EightTwoSeven EightThreeSevenScore
variable {V : Type*} [DecidableEq V]

private theorem ascending_four_high (K : Finset ℕ) (hc : K.card = 4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ K = {a,b,c,d} := by
  have hn : K.Nonempty := card_pos.mp (by omega)
  let a := K.min' hn
  have ha : a ∈ K := min'_mem _ _
  have hr : (K.erase a).card = 3 := by rw [card_erase_of_mem ha,hc]
  obtain ⟨b,c,d,hbc,hcd,hK⟩ := ThreeSexticNormalize.ascending_three (K.erase a) hr
  have hb : b ∈ K.erase a := hK.symm ▸ mem_insert_self ..
  have hab : a < b := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1.symm
  exact ⟨a,b,c,d,hab,hbc,hcd,by rw [← hK,insert_erase ha]⟩

private theorem ascending_five_high (K : Finset ℕ) (hc : K.card = 5) :
    ∃ a b c d e : ℕ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ K = {a,b,c,d,e} := by
  have hn : K.Nonempty := card_pos.mp (by omega)
  let a := K.min' hn
  have ha : a ∈ K := min'_mem _ _
  have hr : (K.erase a).card = 4 := by rw [card_erase_of_mem ha,hc]
  obtain ⟨b,c,d,e,hbc,hcd,hde,hK⟩ := ascending_four_high (K.erase a) hr
  have hb : b ∈ K.erase a := hK.symm ▸ mem_insert_self ..
  have hab : a < b := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1.symm
  exact ⟨a,b,c,d,e,hab,hbc,hcd,hde,by rw [← hK,insert_erase ha]⟩

private theorem width_top : ∀ a ∈ List.range 256, width a = 8 → a = 255 := by decide +kernel
/-- In the eight-point problem, three seven-sets and five sextics
suffice without restrictions on lower ranks. A witness quintuple of
sextics restricts the negative contributions to the score. -/
theorem cardinalityWeighted_eight_three_sevens_many_sixes
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (he : (F.filter (fun A => A.card = 7)).card = 3)
    (hs : 5 ≤ (F.filter (fun A => A.card = 6)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change 5 ≤ S.card at hs
  obtain ⟨f,hf,rank,join,inj,seven⟩ := encode_three_seven_family F U hU hsub he
  let M := F.image f
  let IS := S.image f
  have hc : IS.card = S.card := card_image_of_injOn (fun A ha B hb h =>
    inj A (hsub _ (mem_filter.mp ha).1) B (hsub _ (mem_filter.mp hb).1) h)
  have S6 (a : ℕ) (ha : a ∈ IS) : a ∈ sixMasks := by
    obtain ⟨A,hAM,rfl⟩ := mem_image.mp ha
    obtain ⟨haF,ha6⟩ := mem_filter.mp hAM
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (hf _ haF),
      by rw [rank _ haF,ha6]; rfl⟩)
  have hi : E.image f = {127,191,223} := by
    have sub : E.image f ⊆ {127,191,223} := by
      intro z hz
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨hA,h⟩ := mem_filter.mp ha
      simpa only [mem_insert,mem_singleton] using seven A hA h
    apply eq_of_subset_of_card_le sub
    have ch : (E.image f).card = 3 :=
      (card_image_of_injOn (fun A ha B hb h =>
        inj A (hsub _ (mem_filter.mp ha).1) B (hsub _ (mem_filter.mp hb).1) h)).trans he
    rw [ch]
    decide
  have hiM : ({127,191,223} : Finset ℕ) ⊆ M := by
    rw [← hi]
    exact image_subset_image (filter_subset ..)
  have top : f U = 255 := width_top _ (List.mem_range.mpr (hf _ htop)) ((rank _ htop).trans hU)
  have topM : 255 ∈ M := top ▸ mem_image_of_mem _ htop
  obtain ⟨P,hP,hP5⟩ := exists_subset_card_eq (show 5 ≤ IS.card by omega)
  obtain ⟨a,b,c,d,e,hab,hbc,hcd,hde,hset⟩ := ascending_five_high P hP5
  let H := [a,b,c,d,e]
  have hmH (x : ℕ) (hx : x ∈ H) : x ∈ IS := by
    apply hP
    rw [hset]
    simpa [H,mem_insert,mem_singleton] using hx
  have sextic (a : ℕ) (ha : a ∈ IS) (x : ℕ) (hx : x ∈ M) : keeps a x = true := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    have haa := (mem_filter.mp hA).2
    have H1 := (mem_filter.mp hA).1
    have wf := hu _ H1 _ hX
    have cr := card_le_card (subset_union_left : A ⊆ A ∪ X)
    have uw := card_le_card (hsub _ wf)
    rw [hU] at uw
    unfold keeps tripleHigh
    rw [← join]
    simp only [Bool.or_eq_true,beq_iff_eq]
    rcases (show (A ∪ X).card = 6 ∨ (A ∪ X).card = 7 ∨ (A ∪ X).card = 8 by omega) with h|h|h
    · exact Or.inl (congrArg f (eq_of_subset_of_card_le subset_union_left (by omega : (A ∪ X).card ≤ A.card)).symm)
    · rcases seven _ wf h with h|h|h
      · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (width_top _ (List.mem_range.mpr (hf _ wf)) ((rank _ wf).trans h)))
  have actual (x : ℕ) (hx : x ∈ IS) (y : ℕ) (hy : y ∈ IS) (hlt : x < y) : tripleHigh x y = true := by
    have h := sextic x hx y (image_subset_image (filter_subset ..) hy)
    obtain ⟨X,hX,ex⟩ := mem_image.mp hx
    obtain ⟨Y,hY,ey⟩ := mem_image.mp hy
    have hyf := (mem_filter.mp hY).1
    have hxf := (mem_filter.mp hX).1
    have q : x ||| y ≠ x := by
      intro e
      have eq : f (X ∪ Y) = f X := by rw [join,ex,ey,e]
      have eqS := inj _ (union_subset (hsub _ hxf) (hsub _ hyf)) _ (hsub _ hxf) eq
      have hle := eq_of_subset_of_card_le (show Y ⊆ X from eqS ▸ subset_union_right)
        (by rw [(mem_filter.mp hY).2,(mem_filter.mp hX).2])
      exact hlt.ne (ex.symm.trans ((congrArg f hle).symm.trans ey))
    simpa [keeps,q] using h
  have aS : a ∈ IS := hmH _ List.mem_cons_self
  have bS : b ∈ IS := hmH _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have cS : c ∈ IS := hmH _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have dS : d ∈ IS := hmH _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have eS : e ∈ IS := hmH _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have highRank (u : ℕ) (huS : u ∈ IS) : width u = 6 :=
    beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp (S6 u huS))).2
  have inPair (u : ℕ) (huS : u ∈ IS) (hlt : b < u) : u ∈ pairPool a b := by
    have ur := (List.mem_filter.mp (List.mem_toFinset.mp (S6 u huS))).1
    exact List.mem_filter.mpr ⟨ur,by simp [highRank _ huS,hlt,
      actual a aS u huS (hab.trans hlt),actual b bS u huS hlt]⟩
  have inTriple (u : ℕ) (huS : u ∈ IS) (hlt : c < u) : u ∈ triplesPool a b c := by
    exact List.mem_filter.mpr ⟨inPair u huS (hbc.trans hlt),
      by simp [hlt,actual c cS u huS hlt]⟩
  have cert : profitable H := allNeeded a b c d e (S6 _ aS) (S6 _ bS) hab
    (actual _ aS _ bS hab) (inPair c cS hbc) (inTriple d dS hcd)
    (inTriple e eS (hcd.trans hde)) hde (actual _ dS _ eS hde)
  obtain ⟨q,hq,pot⟩ := cert
  have hKnown : (known H).toFinset ⊆ M := by
    intro x hx
    have hh := List.mem_toFinset.mp hx
    simp only [known,List.mem_cons] at hh
    rcases hh with rfl|rfl|rfl|rfl|hh
    · exact topM
    · exact hiM (mem_insert_self ..)
    · exact hiM (mem_insert_of_mem (mem_insert_self ..))
    · exact hiM (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · exact image_subset_image (filter_subset ..) (hmH _ hh)
  obtain ⟨D,hD,hdq⟩ := mem_image.mp (hKnown (List.mem_toFinset.mpr hq))
  have qsize : 6 ≤ D.card := by
    rw [← rank _ hD,hdq]
    simp only [known,List.mem_cons] at hq
    rcases hq with rfl|rfl|rfl|rfl|hh
    all_goals first | decide +kernel | exact (highRank _ (hmH _ hh)).ge
  have elig (A : Finset V) (ha : A ∈ F) (h3 : 3 ≤ A.card) (h5 : A.card ≤ 5) :
      f A ∈ eligible H := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hf _ ha),?_⟩,?_⟩
    · simp [rank _ ha,h3,h5]
    · exact List.all_eq_true.mpr (fun r hr => sextic _ (hmH _ hr) _ (mem_image_of_mem _ ha))
  have hN : (known H).Nodup := by
    have hh (z : ℕ) (hZ : width z ≠ 6) : z ∉ H := fun hz => hZ (highRank _ (hmH _ hz))
    have x1 : 255 ∉ H := hh _ (by decide +kernel)
    have x2 : 127 ∉ H := hh _ (by decide +kernel)
    have x3 : 191 ∉ H := hh _ (by decide +kernel)
    have x4 : 223 ∉ H := hh _ (by decide +kernel)
    simp [known,x1,x2,x3,x4]
    simp [H,hab.ne,hbc.ne,hcd.ne,hde.ne,(hab.trans hbc).ne,(hab.trans (hbc.trans hcd)).ne,
      (hab.trans (hbc.trans (hcd.trans hde))).ne,(hbc.trans hcd).ne,
      (hbc.trans (hcd.trans hde)).ne,(hcd.trans hde).ne]
  have lN : (eligible H).Nodup := (List.nodup_range.filter _).filter _
  exact cardinalityWeighted_eight_mask_score F U D f hU hD qsize hsub hu hmin hf rank join inj
    (known H) (eligible H) hN lN hKnown elig (by rw [hdq]; exact pot)

#print axioms cardinalityWeighted_eight_three_sevens_many_sixes
end UnionClosedBoundary
