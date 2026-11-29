import CardinalitySevenComplete
import Mathlib.Data.Finset.Max

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem one_small_outside
    (F : Finset (Finset V)) (U C : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hcF : C ∈ F) (hc : C.card = 7)
    (hxU : x ∈ U) (hxC : x ∉ C)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hout : ∀ A ∈ F, x ∈ A → A ≠ U → A.card ≤ 4)
    (hcount : ((F.filter (fun A => x ∈ A)).erase U).card ≤ 1) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let I := F.filter (fun A => x ∉ A)
  let O := F.filter (fun A => x ∈ A)
  have hb : (I.biUnion id).card ≤ 7 := by
    have hsubset : I.biUnion id ⊆ U.erase x := by
      intro y hy
      obtain ⟨A,hA,hyA⟩ := mem_biUnion.mp hy
      obtain ⟨ha,hax⟩ := mem_filter.mp hA
      exact mem_erase.mpr ⟨fun h => hax (h ▸ hyA),hsub A ha hyA⟩
    have h := card_le_card hsubset
    rwa [card_erase_of_mem hxU,hU] at h
  obtain ⟨k,hk⟩ := cardinalityWeighted_seven I
    ⟨C,mem_filter.mpr ⟨hcF,hxC⟩,card_pos.mp (by omega)⟩
    (fun A hA B hB => by
      obtain ⟨ha,hax⟩ := mem_filter.mp hA
      obtain ⟨hb,hbx⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hu A ha B hb,by simp [hax,hbx]⟩) hb
  have hi := (score_nonneg_iff I k).2 hk
  have hkc : k ∈ U := by
    by_contra hn
    have hna : ∀ A ∈ I, k ∉ A := fun A hA ha => hn (hsub A (mem_filter.mp hA).1 ha)
    have hC : C ∈ I := mem_filter.mpr ⟨hcF,hxC⟩
    have hzero : I.filter (fun A => k ∈ A) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun A hA => hna A (mem_filter.mp hA).1 (mem_filter.mp hA).2)
    have hpos : 0 < ∑ A ∈ I.filter (fun A => k ∉ A), (A.card + 1) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨C,mem_filter.mpr ⟨hC,hna C hC⟩,by omega⟩
    rw [hzero,sum_empty] at hk
    omega
  have hOU : U ∈ O := mem_filter.mpr ⟨htop,hxU⟩
  let N := (O.erase U).filter (fun A => k ∉ A)
  have hN : N.card ≤ 1 := (card_le_card (filter_subset _ _)).trans hcount
  have hOS : 0 ≤ score O k := by
    unfold score
    rw [← sum_erase_add _ _ hOU]
    have htopc : contribution k U = 8 := by simp [contribution,hkc,hU]
    rw [htopc,← sum_filter_add_sum_filter_not (O.erase U) (fun A => k ∉ A)]
    have hnval : -(5 * (N.card : ℤ)) ≤ ∑ A ∈ N, contribution k A := by
      calc
        _ = ∑ _A ∈ N, (-5 : ℤ) := by simp; ring
        _ ≤ _ := by
          apply sum_le_sum
          intro A hA
          obtain ⟨he,hkA⟩ := mem_filter.mp hA
          obtain ⟨hne,ho⟩ := mem_erase.mp he
          obtain ⟨hf,hx⟩ := mem_filter.mp ho
          have hr := hout A hf hx hne
          simp [contribution,hkA]
          omega
    have hp : 0 ≤ ∑ A ∈ (O.erase U).filter (fun A => ¬ k ∉ A), contribution k A := by
      apply sum_nonneg
      intro A hA
      have hka : k ∈ A := by simpa using (mem_filter.mp hA).2
      simp [contribution,hka]
    change 0 ≤ (∑ A ∈ N, contribution k A) + _ + 8
    have hin : (N.card : ℤ) ≤ 1 := by exact_mod_cast hN
    omega
  refine ⟨k,(score_nonneg_iff F k).1 ?_⟩
  unfold score at *
  rw [← sum_filter_add_sum_filter_not F (fun A => x ∈ A)]
  exact add_nonneg hOS hi

/-- The eight-point case with a seven-set and no outside quintic or
larger proper outside member. As usual singleton and pair members can
be handled separately, so the theorem assumes every nonempty member
has at least three elements. -/
theorem cardinalityWeighted_eight_zero_outside_quintics
    (F : Finset (Finset V)) (U C : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hcF : C ∈ F) (hc : C.card = 7)
    (hxU : x ∈ U) (hxC : x ∉ C)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hout : ∀ A ∈ F, x ∈ A → A ≠ U → A.card ≤ 4) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let O := (F.filter (fun A => x ∈ A)).erase U
  by_cases ho : O.card ≤ 1
  · exact one_small_outside F U C x htop hU hcF hc hxU hxC hsub hu hout ho
  have hn : 1 < O.card := by omega
  have hm (A : Finset V) : A ∈ O ↔ A ∈ F ∧ x ∈ A ∧ A ≠ U := by
    simp only [O,mem_erase,mem_filter]
    tauto
  have uclose (A B : Finset V) (ha : A ∈ O) (hb : B ∈ O) : A ∪ B ∈ O := by
    obtain ⟨ha,hax,haU⟩ := (hm A).mp ha
    obtain ⟨hb,hbx,hbU⟩ := (hm B).mp hb
    have ha4 := hout A ha hax haU
    have hb4 := hout B hb hbx hbU
    have hp : 0 < (A ∩ B).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hax,hbx⟩⟩
    have hi := card_union_add_card_inter A B
    exact (hm _).mpr ⟨hu A ha B hb,mem_union_left _ hax,fun h => by rw [h,hU] at hi; omega⟩
  obtain ⟨D,hD,hmax⟩ := exists_max_image O Finset.card (card_pos.mp (by omega))
  have allsub (A : Finset V) (hA : A ∈ O) : A ⊆ D := by
    have h := eq_of_subset_of_card_le (subset_union_left : D ⊆ D ∪ A)
      (hmax _ (uclose D A hD hA))
    exact h ▸ subset_union_right
  obtain ⟨DF,Dx,DU⟩ := (hm _).mp hD
  have Dbound := hout D DF Dx DU
  have hnon : (O.erase D).Nonempty := card_pos.mp (by rw [card_erase_of_mem hD]; omega)
  obtain ⟨T,hT⟩ := hnon
  obtain ⟨TD,hTO⟩ := mem_erase.mp hT
  obtain ⟨TF,Tx,TU⟩ := (hm _).mp hTO
  have Tlt := card_lt_card (ssubset_of_subset_of_ne (allsub T hTO) TD)
  have T3' := hmin T TF ⟨x,Tx⟩
  have T3 : T.card = 3 := by omega
  have D4 : D.card = 4 := by omega
  have Diff : (D \ T).card = 1 := by
    rw [card_sdiff_of_subset (allsub T hTO),D4,T3]
  obtain ⟨v,hv⟩ := card_eq_one.mp Diff
  have hvDT : v ∈ D \ T := by rw [hv]; exact mem_singleton_self v
  obtain ⟨vD,vT⟩ := mem_sdiff.mp hvDT
  have vU := hsub D DF vD
  have vx : v ≠ x := fun e => vT (e ▸ Tx)
  have allmiss (A : Finset V) (ha : A ∈ F) (hav : v ∉ A) : A = ∅ ∨ A = T := by
    have naU : A ≠ U := fun e => hav (e.symm ▸ vU)
    by_cases ax : x ∈ A
    · right
      have Ao := (hm A).mpr ⟨ha,ax,naU⟩
      have AD := allsub A Ao
      have AT : A ⊆ T := by
        intro y hy
        by_contra h
        have hy' : y ∈ D \ T := mem_sdiff.mpr ⟨AD hy,h⟩
        rw [hv,mem_singleton] at hy'
        exact hav (hy' ▸ hy)
      exact eq_of_subset_of_card_le AT (by rw [T3]; exact hmin A ha ⟨x,ax⟩)
    · left
      by_contra ha0
      have eqAU : A ∪ T ≠ U := fun e => (mem_union.mp (e.symm ▸ vU)).elim hav vT
      have AuTo := (hm _).mpr ⟨hu A ha T TF,mem_union_right _ Tx,eqAU⟩
      have AD : A ⊆ D := subset_union_left.trans (allsub _ AuTo)
      have ADe : A ⊆ D.erase x := fun y hy => mem_erase.mpr ⟨fun e => ax (e ▸ hy),AD hy⟩
      have D3 : (D.erase x).card = 3 := by rw [card_erase_of_mem Dx,D4]
      have hAc := hmin A ha (nonempty_iff_ne_empty.mpr ha0)
      have hEq := eq_of_subset_of_card_le ADe (by omega : (D.erase x).card ≤ A.card)
      exact hav (hEq.symm ▸ mem_erase.mpr ⟨vx,vD⟩)
  refine ⟨v,?_⟩
  have hbad : F.filter (fun A => v ∉ A) ⊆ ({∅,T} : Finset (Finset V)) := by
    intro A h
    obtain ⟨ha,hvA⟩ := mem_filter.mp h
    rcases allmiss A ha hvA with h | h <;> simp [h]
  have hTne : (∅ : Finset V) ≠ T := fun e => by simp [← e] at T3
  have hleft : (∑ A ∈ F.filter (fun A => v ∉ A), (A.card + 1)) ≤ 5 := by
    calc
      _ ≤ ∑ A ∈ ({∅,T} : Finset (Finset V)), (A.card + 1) :=
        sum_le_sum_of_subset_of_nonneg hbad (fun _ _ _ => Nat.zero_le _)
      _ = 5 := by simp [hTne,T3]
  have hright : 8 ≤ ∑ A ∈ F.filter (fun A => v ∈ A), A.card := by
    rw [← hU]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨htop,vU⟩)
  omega

#print axioms cardinalityWeighted_eight_zero_outside_quintics
end UnionClosedBoundary
