import CardinalityEightThreeSexticCoreShapesBoard

namespace UnionClosedBoundary.ThreeSexticNormalize
open Finset EightOneSeven TwoSexticQuartics

theorem ascending_three (K : Finset ℕ) (hc : K.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ K = {a,b,c} := by
  have hn : K.Nonempty := card_pos.mp (by omega)
  let a := K.min' hn
  have ha : a ∈ K := min'_mem _ _
  have hr : (K.erase a).card = 2 := by rw [card_erase_of_mem ha,hc]
  obtain ⟨b,c,hbc,hK⟩ := card_eq_two.mp hr
  have hb : b ∈ K.erase a := hK.symm ▸ mem_insert_self _ _
  have hcm : c ∈ K.erase a := hK.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hab : a < b := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1.symm
  have hac : a < c := lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hcm).2) (mem_erase.mp hcm).1.symm
  have e : K = {a,b,c} := by rw [← hK,insert_erase ha]
  rcases lt_or_gt_of_ne hbc with h|h
  · exact ⟨a,b,c,hab,h,e⟩
  · refine ⟨a,c,b,hac,h,?_⟩
    rw [e]
    ext t
    simp only [mem_insert,mem_singleton]
    tauto

theorem covered_has_host (S : Finset ℕ) (a : ℕ) (h : a ∈ covered S 3) :
    ∃ d ∈ S, contained a d = true := by
  have hh := (List.mem_filter.mp h).2
  unfold cover at hh
  obtain ⟨d,hd,hr⟩ := List.any_eq_true.mp hh
  exact ⟨d,decide_eq_true_eq.mp (List.mem_filter.mp hd).2,hr⟩

theorem noHost_iff (S : Finset ℕ) (hS : ∀ d ∈ S, d ∈ sextics) (R : List ℕ) :
    noHost S R = true ↔ ¬ ∃ d ∈ S, ∀ a ∈ R, contained a d = true := by
  unfold noHost
  simp only [List.all_eq_true,List.any_eq_true,List.mem_filter,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro h ⟨d,hd,ha⟩
    obtain ⟨a,haR,hf⟩ := h d ⟨hS d hd,hd⟩
    have ht := ha a haR
    rw [ht] at hf
    contradiction
  · intro h d hd
    by_contra! hn
    have hD : d ∈ S := hd.2
    apply h
    refine ⟨d,hD,fun a ha => ?_⟩
    cases e : contained a d with
    | false => exact False.elim (hn a ha e)
    | true => rfl

theorem rootJoins_member (M : Finset ℕ) (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M)
    (R : List ℕ) (hR : ∀ a ∈ R, a ∈ M) :
    ∀ a ∈ rootJoins R, a = 0 ∨ a ∈ M := by
  let f (acc : List ℕ) (r : ℕ) := acc ++ acc.map (fun a => a ||| r)
  have fold (R L : List ℕ) (hR : ∀ a ∈ R, a ∈ M)
      (hL : ∀ a ∈ L, a = 0 ∨ a ∈ M) : ∀ a ∈ R.foldl f L, a = 0 ∨ a ∈ M := by
    induction R generalizing L with
    | nil => exact hL
    | cons r rs ih =>
      simp only [List.foldl_cons]
      apply ih _ (fun a ha => hR a (List.mem_cons_of_mem _ ha))
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hL _ ha
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        rcases hL _ hb with rfl|hb
        · exact Or.inr (by simpa using hR r List.mem_cons_self)
        · exact Or.inr (hu _ hb _ (hR r List.mem_cons_self))
  exact fold R [0] hR (by simp)

theorem normalized_numeric_core (S M T : Finset ℕ)
    (hshape : shape S) (hS : ∀ d ∈ S, d ∈ sextics)
    (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M)
    (ha : ∀ a ∈ M, allowed S a = true)
    (hT : T ⊆ M) (ht : 15 ≤ T.card)
    (hc : ∀ a ∈ T, a ∈ covered S 3) (hs : S.card = 3) :
    ∃ d ∈ S, ∀ a ∈ T, contained a d = true := by
  classical
  have finish (R : List ℕ) (hn : R.Nodup) (hr : ∀ a ∈ R, a ∈ T)
      (check : mixedCheck3 S R) : False := by
    have roots := rootJoins_member M hu R (fun a ha => hT (hr a ha))
    have edge (a : ℕ) (ha' : a ∈ T) (b : ℕ) (hb : b ∈ T) :
        pureGood S (rootJoins R) a b = true := by
      apply List.all_eq_true.mpr
      intro z hz
      have hab := hu a (hT ha') b (hT hb)
      rcases roots z hz with rfl|hm
      · simpa using ha _ hab
      · exact ha _ (hu _ hab _ hm)
    let L := T \ R.toFinset
    have hlen : 15-R.length ≤ L.card := by
      rw [card_sdiff_of_subset (fun a ha => hr a (List.mem_toFinset.mp ha)),List.toFinset_card_of_nodup hn]
      omega
    have lm (a : ℕ) (ha : a ∈ L) : a ∈ mixedBoard3 S R := by
      obtain ⟨haT,hR⟩ := mem_sdiff.mp ha
      apply List.mem_filter.mpr
      refine ⟨hc a haT,?_⟩
      simp only [Bool.and_eq_true,Bool.not_eq_true',edge a haT a haT,and_true]
      exact Bool.eq_false_iff.mpr (fun e => hR (List.mem_toFinset.mpr (List.contains_iff_mem.mp e)))
    have hm := searchPairedClique_complete (pureGood S (rootJoins R)) 64 (15-R.length)
      (mixedBoard3 S R) (mixedBoard3Len S R) L lm hlen
      (fun a ha b hb _ => edge a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1)
    exact Bool.noConfusion (check.symm.trans hm)
  have allowRoots (R : List ℕ) (hr : ∀ a ∈ R, a ∈ T) :
      (rootJoins R).all (allowed S) = true := by
    apply List.all_eq_true.mpr
    intro a hm
    rcases rootJoins_member M hu R (fun z hz => hT (hr z hz)) a hm with rfl|h
    · simp [allowed,width]
    · exact ha _ h
  have pairs (a : ℕ) (ha : a ∈ T) (b : ℕ) (hb : b ∈ T) :
      ∃ d ∈ S, contained a d = true ∧ contained b d = true := by
    have ordered (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) (hl : x < y) :
        ∃ d ∈ S, contained x d = true ∧ contained y d = true := by
      by_contra h
      have hh : noHost S [x,y] = true := (noHost_iff S hS _).mpr (by simpa using h)
      have hr (a : ℕ) (ha : a ∈ [x,y]) : a ∈ T := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl <;> assumption
      have check := normalizedTwo S hshape x (hc x hx) y (hc y hy) hl hh (allowRoots _ hr)
      exact finish _ (by simp [hl.ne]) hr check
    rcases lt_trichotomy a b with hab|rfl|hba
    · exact ordered a ha b hb hab
    · obtain ⟨d,hd,h⟩ := covered_has_host S a (hc a ha)
      exact ⟨d,hd,h,h⟩
    · obtain ⟨d,hd,hy,hx⟩ := ordered b hb a ha hba
      exact ⟨d,hd,hx,hy⟩
  by_contra! h
  obtain ⟨x,y,z,_,_,sS⟩ := ascending_three S hs
  obtain ⟨a,ha,hx⟩ := h x (sS.symm ▸ mem_insert_self ..)
  obtain ⟨b,hb,hy⟩ := h y (sS.symm ▸ mem_insert_of_mem (mem_insert_self ..))
  obtain ⟨c,hc',hz⟩ := h z (sS.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  let R : Finset ℕ := {a,b,c}
  have Rno : ¬ ∃ d ∈ S, ∀ w ∈ R, contained w d = true := by
    rintro ⟨d,hd,hh⟩
    rw [sS,mem_insert,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact hx (hh a (mem_insert_self ..))
    · exact hy (hh b (mem_insert_of_mem (mem_insert_self ..)))
    · exact hz (hh c (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  have rS : R ⊆ T := by
    intro v hv
    simp only [R,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  have r3 : R.card = 3 := by
    have hcap : R.card ≤ 3 := by
      have h1 : R.card ≤ ({b,c} : Finset ℕ).card + 1 := card_insert_le _ _
      have h2 : ({b,c} : Finset ℕ).card ≤ 2 := card_insert_le _ _
      omega
    have hn : R.Nonempty := ⟨a,mem_insert_self ..⟩
    have hp := card_pos.mpr hn
    by_contra hne
    rcases (show R.card = 1 ∨ R.card = 2 by omega) with r1|r2
    · obtain ⟨e,he⟩ := card_eq_one.mp r1
      have heT : e ∈ T := rS (he.symm ▸ mem_singleton_self _)
      obtain ⟨d,hd,h⟩ := covered_has_host S e (hc e heT)
      exact Rno ⟨d,hd,fun w hw => by rw [he,mem_singleton] at hw; exact hw.symm ▸ h⟩
    · obtain ⟨e,f,_,he⟩ := card_eq_two.mp r2
      have heT : e ∈ T := rS (he.symm ▸ mem_insert_self ..)
      have hfT : f ∈ T := rS (he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨d,hd,hg,hh⟩ := pairs e heT f hfT
      refine Rno ⟨d,hd,?_⟩
      intro w hw
      rw [he,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl <;> assumption
  obtain ⟨e,f,g,hef,hfg,rR⟩ := ascending_three R r3
  have rr (w : ℕ) (hw : w ∈ [e,f,g]) : w ∈ T :=
    rS (by simpa [rR] using hw)
  have re := rr e List.mem_cons_self
  have rf := rr f (List.mem_cons_of_mem _ List.mem_cons_self)
  have rg := rr g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have pairFalse (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) : noHost S [x,y] = false := by
    obtain ⟨d,hd,hx,hy⟩ := pairs x hx y hy
    apply Bool.eq_false_iff.mpr
    intro hh
    exact (noHost_iff S hS _).mp hh ⟨d,hd,by simpa using And.intro hx hy⟩
  have last : noHost S [e,f,g] = true := (noHost_iff S hS _).mpr (fun ⟨d,hd,h⟩ =>
    Rno ⟨d,hd,fun w hw => h w (by simpa [rR] using hw)⟩)
  have check := normalizedThree S hshape e (hc e re) f (hc f rf) hef (pairFalse e re f rf)
    g (hc g rg) hfg (pairFalse e re g rg) (pairFalse f rf g rg) last (allowRoots _ rr)
  exact finish _ (by simp [hef.ne,hfg.ne,(hef.trans hfg).ne]) rr check

#print axioms normalized_numeric_core
end UnionClosedBoundary.ThreeSexticNormalize
