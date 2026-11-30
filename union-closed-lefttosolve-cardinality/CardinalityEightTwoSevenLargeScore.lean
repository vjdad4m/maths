import CardinalityEightTwoSevenLargeScoreBoard
import CardinalityEightThreeSexticComplete
import CardinalityEightThreeSexticNumericBridge

namespace UnionClosedBoundary
open Finset EightOneSeven EightTwoSeven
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

private theorem list_sum_distinct (l : List ℕ) (h : l.Nodup) (f : ℕ → ℤ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,ih hl]
    rw [sum_insert (fun hm => ha (List.mem_toFinset.mp hm))]

private theorem width_top : ∀ a ∈ List.range 256, width a = 8 → a = 255 := by decide +kernel
private theorem width_zero : ∀ a ∈ List.range 256, width a = 0 → a = 0 := by decide +kernel

/-- Two seven-sets suffice in the eight-point conjecture, irrespective of
the remaining ranks. In the region with at least four sextics, four
witness sextics determine an eligible set board, and one of the two
seven-points averages or the full average already proves the score. -/
theorem cardinalityWeighted_eight_exactly_two_sevens
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (he : (F.filter (fun A => A.card = 7)).card = 2) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  by_cases hsl : S.card ≤ 3
  · exact cardinalityWeighted_eight_at_most_three_sixes F U htop hU hsub hu hmin hsl
  obtain ⟨f,hf,rank,join,inj,seven⟩ := encode_two_seven_family F U hU hsub he
  let M := F.image f
  let IS := S.image f
  have hc : IS.card = S.card := card_image_of_injOn (fun A ha B hb h =>
    inj A (hsub _ (mem_filter.mp ha).1) B (hsub _ (mem_filter.mp hb).1) h)
  have S6 (a : ℕ) (ha : a ∈ IS) : a ∈ sixMasks := by
    obtain ⟨A,hAM,rfl⟩ := mem_image.mp ha
    obtain ⟨haF,ha6⟩ := mem_filter.mp hAM
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (hf _ haF),
      by rw [rank _ haF,ha6]; rfl⟩)
  have hi : E.image f = {127,191} := by
    have sub : E.image f ⊆ {127,191} := by
      intro z hz
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨hA,h⟩ := mem_filter.mp ha
      simpa only [mem_insert,mem_singleton] using seven A hA h
    apply eq_of_subset_of_card_le sub
    have ch : (E.image f).card = 2 :=
      (card_image_of_injOn (fun A ha B hb h =>
        inj A (hsub _ (mem_filter.mp ha).1) B (hsub _ (mem_filter.mp hb).1) h)).trans he
    rw [ch]
    decide
  have hiM : ({127,191} : Finset ℕ) ⊆ M := by
    rw [← hi]
    exact image_subset_image (filter_subset ..)
  have top : f U = 255 := width_top _ (List.mem_range.mpr (hf _ htop)) ((rank _ htop).trans hU)
  have topM : 255 ∈ M := top ▸ mem_image_of_mem _ htop
  obtain ⟨P,hP,hP4⟩ := exists_subset_card_eq (show 4 ≤ IS.card by omega)
  obtain ⟨a,b,c,d,hab,hbc,hcd,hset⟩ := ascending_four_high P hP4
  let H := [a,b,c,d]
  have hmH (x : ℕ) (hx : x ∈ H) : x ∈ IS := by
    apply hP
    rw [hset]
    simpa [H,mem_insert,mem_singleton] using hx
  have sextic (a : ℕ) (ha : a ∈ IS) (x : ℕ) (hx : x ∈ M) : sexticKeeps a x = true := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    have haa := (mem_filter.mp hA).2
    have H1 := (mem_filter.mp hA).1
    have wf := hu _ H1 _ hX
    have cr := card_le_card (subset_union_left : A ⊆ A ∪ X)
    have uw := card_le_card (hsub _ wf)
    rw [hU] at uw
    unfold sexticKeeps fastHigh
    rw [← join]
    simp only [Bool.or_eq_true,beq_iff_eq]
    rcases (show (A ∪ X).card = 6 ∨ (A ∪ X).card = 7 ∨ (A ∪ X).card = 8 by omega) with h|h|h
    · exact Or.inl (congrArg f (eq_of_subset_of_card_le subset_union_left (by omega : (A ∪ X).card ≤ A.card)).symm)
    · rcases seven _ wf h with h|h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (width_top _ (List.mem_range.mpr (hf _ wf)) ((rank _ wf).trans h)))
  have actual (x : ℕ) (hx : x ∈ IS) (y : ℕ) (hy : y ∈ IS) (hlt : x < y) : fastHigh x y = true := by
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
    simpa [sexticKeeps,q] using h
  have aS : a ∈ IS := hmH _ List.mem_cons_self
  have bS : b ∈ IS := hmH _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have cS : c ∈ IS := hmH _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have dS : d ∈ IS := hmH _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have val : fourHighValid a b c d = true := by
    simp [fourHighValid,actual _ aS _ bS hab,actual _ aS _ cS (hab.trans hbc),
      actual _ aS _ dS (hab.trans (hbc.trans hcd)),actual _ bS _ cS hbc,
      actual _ bS _ dS (hbc.trans hcd),actual _ cS _ dS hcd]
  have cert : sourceOfScore H := certifiedFour a b c d (S6 _ aS) (S6 _ bS) (S6 _ cS)
    (S6 _ dS) hab hbc hcd val
  have ew : ∃ q ∈ ({255,127,191} : Finset ℕ), 0 < profileScore H q := by
    rcases cert with h|h|h
    · exact ⟨255,mem_insert_self ..,h⟩
    · exact ⟨127,mem_insert_of_mem (mem_insert_self ..),h⟩
    · exact ⟨191,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)),h⟩
  obtain ⟨q,hq,pot⟩ := ew
  have qM : q ∈ M := by
    rcases mem_insert.mp hq with rfl|hq
    · exact topM
    · exact hiM hq
  obtain ⟨Q,hQ,fQ⟩ := mem_image.mp qM
  have qwidth : 7 ≤ width q ∧ width q ≤ 8 := by
    have hn : ∀ x ∈ ({255,127,191} : Finset ℕ), 7 ≤ width x ∧ width x ≤ 8 := by decide +kernel
    exact hn q hq
  have qsize : 7 ≤ Q.card ∧ Q.card ≤ 8 := by
    have h : width q = Q.card := fQ ▸ rank _ hQ
    rwa [h] at qwidth
  let L := 255::127::191::H
  let H0 := L.toFinset
  let B := (viable H).toFinset
  have hLnew (x : ℕ) (hx : x ∈ H) : width x = 6 := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp (hmH x hx)
    exact (rank _ (mem_filter.mp hA).1).trans (mem_filter.mp hA).2
  have hL : L.Nodup := by
    have ht : ∀ x ∈ H, x ∉ ([255,127,191] : List ℕ) := by
      intro x hx hz
      have h := hLnew x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl <;> exact (by decide +kernel : width _ ≠ 6) h
    have ha' : a ≠ b := hab.ne
    have hb' : a ≠ c := (hab.trans hbc).ne
    have hc' : a ≠ d := (hab.trans (hbc.trans hcd)).ne
    simp only [L,List.nodup_cons,List.mem_cons] 
    refine ⟨?_,?_,?_,?_⟩
    · exact fun e => e.elim (by decide) (fun e => e.elim (by decide) (fun hz => ht 255 hz (by simp)))
    · exact fun e => e.elim (by decide) (fun hz => ht 127 hz (by simp))
    · exact fun hz => ht 191 hz (by simp)
    · simp [H,ha',hb',hc',hbc.ne,(hbc.trans hcd).ne,hcd.ne]
  have hH0 : H0 ⊆ M := by
    intro x hx
    have m := List.mem_toFinset.mp hx
    simp only [L,List.mem_cons] at m
    rcases m with rfl|rfl|rfl|h
    · exact topM
    · exact hiM (mem_insert_self ..)
    · exact hiM (mem_insert_of_mem (mem_singleton_self _))
    · exact image_subset_image (filter_subset ..) (hmH x h)
  let tail := M \ H0
  have hlow (x : ℕ) (hx : x ∈ M) (h34 : 3 ≤ width x ∧ width x ≤ 4) : x ∈ B := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hf _ hA),decide_eq_true_eq.mpr h34⟩,?_⟩
    exact List.all_eq_true.mpr (fun s hs => sextic _ (hmH _ hs) _ (mem_image_of_mem _ hA))
  have relate (A : Finset V) (ha : A ∈ F) :
      scoreMask q (f A) = ∑ k ∈ Q, contribution k A := by
    have i : (A.card : ℤ)+(Q.card : ℤ)-((A ∪ Q).card : ℤ) = ((A ∩ Q).card : ℤ) := by
      have hh := card_union_add_card_inter A Q
      omega
    rw [restricted_contribution]
    unfold scoreMask
    rw [rank _ ha,← fQ,rank _ hQ,← join,rank _ (hu _ ha _ hQ)]
    dsimp only
    rw [i]
  have wpos (A : Finset V) (ha : A ∈ F) (h5 : 5 ≤ A.card) : 0 ≤ scoreMask q (f A) := by
    rw [relate A ha,restricted_contribution]
    have hj := card_union_add_card_inter A Q
    have hw := card_le_card (union_subset (hsub _ ha) (hsub _ hQ))
    rw [hU] at hw
    have hA := card_le_card (hsub _ ha)
    rw [hU] at hA
    rcases (show A.card = 5 ∨ A.card = 6 ∨ A.card = 7 ∨ A.card = 8 by omega) with j|j|j|j <;>
      rcases (show Q.card = 7 ∨ Q.card = 8 by omega) with k|k <;> rw [j,k] <;> norm_num <;> omega
  have wz : width 0 = 0 := by decide +kernel
  have kind (x : ℕ) (hx : x ∈ tail) :
      (if x ∈ B then min 0 (scoreMask q x) else 0) -
      (if x = 0 then (width q : ℤ) else 0) ≤ scoreMask q x := by
    obtain ⟨hxM,_⟩ := mem_sdiff.mp hx
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hxM
    have mr := rank _ hA
    have ha0 : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases hn : A.Nonempty
      · exact Or.inr (hmin _ hA hn)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
    by_cases hh : 5 ≤ A.card
    · have h0 : f A ≠ 0 := by intro z; rw [z,wz] at mr; omega
      have wp := wpos A hA hh
      by_cases hv : f A ∈ B <;> simp [hv,h0,wp]
    by_cases hz : A.card = 0
    · have eq : f A = 0 := width_zero _ (List.mem_range.mpr (hf _ hA)) (mr.trans hz)
      have bend : scoreMask q 0 = -(width q : ℤ) := by simp [scoreMask,wz]
      rw [eq,bend]
      by_cases hv : (0 : ℕ) ∈ B <;> simp [hv]
    have h34 : 3 ≤ width (f A) ∧ width (f A) ≤ 4 := by omega
    have hv := hlow _ (mem_image_of_mem _ hA) h34
    have h0 : f A ≠ 0 := by intro z; rw [z,wz] at mr; omega
    simp [hv,h0]
  have vb : (viable H).Nodup := (List.nodup_range.filter _).filter _
  have habs :
      (∑ x ∈ B, min 0 (scoreMask q x)) - (width q : ℤ) ≤ ∑ x ∈ tail, scoreMask q x := by
    have k := sum_le_sum kind
    rw [sum_sub_distrib] at k
    simp only [← sum_filter,sum_const,nsmul_eq_mul] at k
    have hpart : tail.filter (fun x => x ∈ B) ⊆ B := fun x hx => (mem_filter.mp hx).2
    have part := sum_sdiff (f := fun x => min (0 : ℤ) (scoreMask q x)) hpart
    have n : (∑ x ∈ B \ (tail.filter (fun x => x ∈ B)), min (0 : ℤ) (scoreMask q x)) ≤ 0 :=
      sum_nonpos (fun _ _ => min_le_left ..)
    have c0 : (tail.filter (fun x => x = 0)).card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      ((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
    have w0 : ((tail.filter (fun x => x = 0)).card : ℤ) * width q ≤ width q := by
      rcases (show (tail.filter (fun x => x = 0)).card = 0 ∨
        (tail.filter (fun x => x = 0)).card = 1 by omega) with h|h <;> rw [h] <;> norm_num
    omega
  have potF : -(width q : ℤ) < ∑ a ∈ M, scoreMask q a := by
    unfold profileScore at pot
    rw [list_sum_distinct _ hL,list_sum_distinct _ vb] at pot
    change 0 < (∑ x ∈ H0, scoreMask q x) + (∑ x ∈ B, min 0 (scoreMask q x)) at pot
    have split := sum_sdiff (f := scoreMask q) hH0
    change (∑ x ∈ tail, scoreMask q x) + (∑ x ∈ H0, scoreMask q x) = ∑ x ∈ M, scoreMask q x at split
    omega
  have total : (∑ a ∈ M, scoreMask q a) = ∑ k ∈ Q, score F k := by
    unfold M
    rw [sum_image (fun A ha B hb h => inj A (hsub _ ha) B (hsub _ hb) h)]
    rw [sum_congr rfl relate]
    simp only [score,sum_comm (s := F)]
  by_contra! hn
  have hneg (k : V) (_ : k ∈ Q) : score F k ≤ -1 := by
    have bad : ¬ 0 ≤ score F k := fun h => (not_le_of_gt (hn k)) ((score_nonneg_iff F k).mp h)
    omega
  have hsum := sum_le_sum hneg
  rw [sum_const,nsmul_eq_mul] at hsum
  rw [total] at potF
  have wq : width q = Q.card := fQ ▸ rank _ hQ
  omega

#print axioms cardinalityWeighted_eight_exactly_two_sevens
end UnionClosedBoundary
