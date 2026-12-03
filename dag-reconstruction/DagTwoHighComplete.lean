import DagTwoHighDistinctLeaves
import DagTwoHighShared

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagDegreeSignatures DagLeafTails DagRepeatedPair DagTwoBitHistogram
open private outs outs_card from DagLeafTails

namespace DagTwoHigh
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

private theorem neighbor_histogram {G : Graph (n+1)} (gt : NoTwoStep G)
    (a : Fin (n+1)) (k : ℕ) :
    highHistogram (G:=G) a k=((outs G a).filter (fun r=>leafCount G r=k)).card := by
  unfold highHistogram
  refine Finset.card_bij' (fun r _=>r.val)
    (fun r h => ⟨r,edge_recv gt (mem_filter.mp (mem_filter.mp h).1).2⟩) ?_ ?_
    (fun _ _=>rfl) (fun _ _=>rfl)
  · intro r hr
    have h := (mem_filter.mp hr).2
    rw [mem_filter]
    exact ⟨mem_filter.mpr ⟨mem_univ _,h.2⟩,h.1⟩
  · intro r hr
    have h := mem_filter.mp hr
    rw [mem_filter]
    exact ⟨mem_univ _,h.2,(mem_filter.mp h.1).2⟩

private theorem uniform_histogram {G : Graph (n+1)} (gl : Loopless G) (gt : NoTwoStep G)
    (a : Fin (n+1)) (unif : ∀ r,G a r=true → leafCount G r=1) (k : ℕ) :
    highHistogram (G:=G) a k=if k=1 then outdeg G a else 0 := by
  rw [neighbor_histogram gt]
  by_cases one : k=1
  · subst k
    have eq : (outs G a).filter (fun r=>leafCount G r=1)=outs G a := by
      apply filter_eq_self.mpr
      intro r hm
      exact unif r (mem_filter.mp hm).2
    rw [if_pos rfl,eq,outs_card gl]
  · rw [if_neg one]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    have h := mem_filter.mp hr
    exact one (h.2.symm.trans (unif _ (mem_filter.mp h.1).2))

private theorem separates_uniform {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (T : PairTwo G) (U : PairTwo H)
    (unif : ∀ r,highCount T r=1 → leafCount G r=1)
    (sep : Separate T) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) d gl
  have ht := noTwoStep_deck (by omega : 3≤n) d gt
  have su := separate_transfer hn d gl gt (U:=U) sep
  obtain ⟨e,he⟩ := high_equiv hn d gl gt T U
  have ga : ∀ r,G T.a r=true → leafCount G r=1 := by
    intro r a
    exact unif r ((high_one T r).mpr (Or.inl ⟨a,sep r a⟩))
  have ha : ∀ p,H U.a p=true → leafCount H p=1 := by
    intro p a
    let P : Recv H := ⟨p,edge_recv ht a⟩
    let R := e.symm P
    have hs := he R
    have ep : e R=P := e.apply_symm_apply P
    rw [ep] at hs
    have hp := (high_one U p).mpr (Or.inl ⟨a,su p a⟩)
    have eq : leafCount H p=leafCount G R.val := congrFun hs.1 0
    exact eq.trans (unif _ (hs.2.symm.trans hp))
  apply first_bit_suffices hn d gl gt T U
  intro k
  change highHistogram (G:=G) T.a k=highHistogram (G:=H) U.a k
  rw [uniform_histogram gl gt T.a ga,uniform_histogram hl ht U.a ha,T.da,U.da]

theorem reconstruct_pair_two {G H : Graph (n+1)} (hn : 4≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G) (T : PairTwo G) : Iso G H := by
  classical
  obtain ⟨e,he⟩ := full_outdegree_equiv hn d
  obtain ⟨U,_⟩ := paired_transfer hn d T ((he T.b).trans T.db)
  by_cases s : ∃ r,common T r
  · obtain ⟨r,hr⟩ := s
    exact shared_reconstruct hn d gl gt T U hr
  have sep : Separate T := fun r a=>Bool.eq_false_iff.mpr fun b=>s ⟨r,a,b⟩
  by_cases w : ∃ r,highCount T r=1 ∧ leafCount G r≠1
  · obtain ⟨r,hr,lr⟩ := w
    obtain h|h := (high_one T r).mp hr
    · exact separate_distinct_leaves hn d gl gt (flip T) U sep.flip h.2 h.1 lr
    · exact separate_distinct_leaves hn d gl gt T U sep h.2 h.1 lr
  · exact separates_uniform hn d gl gt T U (fun r h=>not_not.mp (not_and.mp (not_exists.mp w r) h)) sep

def AtMostTwoHeavy (G : Graph n) : Prop :=
  (univ.filter (fun v=>1<outdeg G v)).card≤2

/-- A height-one loopless digraph with at most two vertices of outdegree at
least two is reconstructible, regardless of the number of degree-one vertices. -/
theorem reconstruct_at_most_two {G H : Graph (n+1)} (hn : 3≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G) (few : AtMostTwoHeavy G) :
    Iso G H := by
  classical
  by_cases small : n=3
  · subst n
    exact reconstruct_noTwoStep_four d gl gt
  have h4 : 4≤n := by omega
  by_cases distinct : HeavyDistinct G
  · exact DagLeafTails.reconstruct hn d gl gt distinct
  unfold HeavyDistinct at distinct
  push Not at distinct
  obtain ⟨a,b,ad,eq,ab⟩ := distinct
  have only (v : Fin (n+1)) (h : 1<outdeg G v) : v=a ∨ v=b := by
    by_contra c
    push Not at c
    have hs : ({v,a,b} : Finset (Fin (n+1))) ⊆ univ.filter (fun u=>1<outdeg G u) := by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with e|e|e <;> subst k <;> simp [h,ad,←eq]
    have cnt : ({v,a,b} : Finset (Fin (n+1))).card=3 := by simp [c.1,c.2,ab]
    have hh := card_le_card hs
    rw [cnt] at hh
    unfold AtMostTwoHeavy at few
    omega
  let T : Duplicate G (outdeg G a) :=
    ⟨a,b,ab,ad,rfl,eq.symm,
      fun v h=>only v (h.symm ▸ ad),
      fun v w h ne _=>False.elim ((only v h).elim (fun e=>ne (congrArg _ e))
        (fun e=>ne ((congrArg _ e).trans eq.symm)))⟩
  by_cases two : outdeg G a=2
  · have P : Duplicate G 2 := two ▸ T
    have bound : ∀ v,outdeg G v≤2 := by
      intro v
      by_contra h
      have hi : 1<outdeg G v := by omega
      obtain e|e := only v hi
      · rw [e,two] at h
        exact h le_rfl
      · rw [e,←eq,two] at h
        exact h le_rfl
    exact reconstruct_pair_two h4 d gl gt ⟨P,bound⟩
  · apply DagRepeatedPairRestore.gap_below_duplicate h4 d gl gt T (k:=2) (by decide) (by omega)
    intro v h
    obtain e|e := only v (by omega)
    · exact two ((congrArg (outdeg G) e).symm.trans h)
    · exact two (eq.trans ((congrArg (outdeg G) e).symm.trans h))

theorem reconstruct_at_most_two_dual {G H : Graph (n+1)} (hn : 3≤n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (few : AtMostTwoHeavy (transpose G)) : Iso G H :=
  transpose_iso (reconstruct_at_most_two hn (transpose_deck d) gl (fun _ _ _ a b=>gt _ _ _ b a) few)

#print axioms reconstruct_at_most_two
#print axioms reconstruct_at_most_two_dual
end DagTwoHigh
