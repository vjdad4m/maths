import DagRepeatedPair
import Mathlib.Data.Fin.VecNotation

open Finset DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagLeafTails DagDegreeSignatures DagRepeatedPair DagBiDegreeSignatures
open private signature_matched from DagSeparatedSink
open private full_card_deg from DagRepeatedPair
open scoped BigOperators

namespace DagUniversalEmitter
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def fan {G : Graph n} (p : Fin n) : Finset (Fin n) :=
  univ.filter (fun v=>v≠p ∧ G p v=true)

theorem fan_card {G : Graph n} (p : Fin n) : (fan (G:=G) p).card=outdeg G p := rfl

theorem fan_subset {G : Graph n} (gt : NoTwoStep G) (p : Fin n) :
    fan (G:=G) p⊆Recv G := by
  intro v hv
  have e := (mem_filter.mp hv).2.2
  exact mem_sdiff.mpr ⟨mem_univ _,fun t=>Bool.false_ne_true
    ((no_incoming_to_tail gt t p).symm.trans e)⟩

private theorem fan_of_count {G : Graph n} (gt : NoTwoStep G) {p : Fin n}
    (eq : outdeg G p=(Recv G).card) : ∀ v∈Recv G,G p v=true := by
  have same := eq_of_subset_of_card_le (fan_subset gt p) (by rw [fan_card,eq])
  intro v hv
  exact (mem_filter.mp (same.symm ▸ hv)).2.2

private theorem fan_count {G : Graph n} (gt : NoTwoStep G) {p : Fin n}
    (pt : p∈tails G) (all : ∀ v∈Recv G,G p v=true) :
    outdeg G p=(Recv G).card := by
  rw [←fan_card]
  congr 1
  apply Subset.antisymm (fan_subset gt p)
  intro v hv
  have ne : v≠p := fun h=>(mem_sdiff.mp hv).2 (h.symm ▸ pt)
  exact mem_filter.mpr ⟨mem_univ _,ne,all v hv⟩

private theorem match_emitter {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (gl : Loopless G) (gt : NoTwoStep G) (hl : Loopless H) (ht : NoTwoStep H)
    {p q : Fin (n+1)} (pt : p∈tails G) (spot : CanSpot G (outdeg G p))
    (same : Iso (card G p) (card H q)) :
    q∈tails H ∧ outdeg H q=outdeg G p := by
  have ss := signature_matched hn deck same
  rw [signature_tail gt pt] at ss
  have tailH : q∈tails H := by
    by_contra e
    let r : Recv H := ⟨q,mem_sdiff.mpr ⟨mem_univ _,e⟩⟩
    obtain ⟨ρ,hρ⟩ := receiver_equiv hn deck gl gt
    have eq := hρ (ρ.symm r)
    rw [ρ.apply_symm_apply] at eq
    change headCode H q=headCode G (ρ.symm r).val at eq
    rw [signature_receiver hl e,eq] at ss
    exact spot _ (ρ.symm r).prop ss.symm
  have eq := congrArg (fun f : Fin (n+1) → ℕ=>∑ j,f j) (signature_matched hn deck same)
  rw [signature_sum gl,signature_sum hl] at eq
  have z : indeg G univ p=0 := indeg_zero_iff.mpr (fun k _ _=>no_incoming_to_tail gt pt k)
  have w : indeg H univ q=0 := indeg_zero_iff.mpr (fun k _ _=>no_incoming_to_tail ht tailH k)
  rw [z,w,add_zero,add_zero] at eq
  exact ⟨tailH,eq.symm⟩

/-- A height-one digraph is reconstructible when a tail that reaches every
receiver can be distinguished from every receiver by its deletion signature.
Other emitter degrees may repeat with arbitrary multiplicity. -/
theorem reconstruct {G H : Graph (n+1)} (hn : 4≤n) (deck : SameDeck G H)
    (gl : Loopless G) (gt : NoTwoStep G) {p : Fin (n+1)} (pt : p∈tails G)
    (all : ∀ v∈Recv G,G p v=true) (spot : CanSpot G (outdeg G p)) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) deck gl
  have ht := noTwoStep_deck (by omega) deck gt
  obtain ⟨π,mate⟩ := deck
  let q := π p
  let dd : SameDeck G H := ⟨π,mate⟩
  have ⟨qt,dq⟩ := match_emitter hn dd gl gt hl ht pt spot (mate p)
  obtain ⟨e,_⟩ := receiver_equiv hn dd gl gt
  have eq : (Recv G).card=(Recv H).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have allH := fan_of_count ht (dq.trans ((fan_count gt pt all).trans eq))
  obtain ⟨σ,hσ⟩ := mate p
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p=q := by simp [τ]
  have hs (i : Fin n) : τ (p.succAbove i)=q.succAbove (σ i) := by simp [τ]
  let E : FIso G (univ.erase p) H (univ.erase q) := cardIso σ hσ
  have receiver_match (i : Fin n) : p.succAbove i∈Recv G ↔ q.succAbove (σ i)∈Recv H := by
    rw [recv_iff,recv_iff]
    have same := full_card_deg gt ht pt qt E (eraseEquiv p i)
    simpa [E,cardIso] using congrArg (fun d : ℕ=>d=0) same
  have eqOut (i : Fin n) : G p (p.succAbove i)=H q (q.succAbove (σ i)) := by
    by_cases h : p.succAbove i∈Recv G
    · rw [all _ h,allH _ ((receiver_match i).mp h)]
    · rw [no_incoming_to_tail gt (not_recv_tail h),
        no_incoming_to_tail ht (not_recv_tail (fun h'=>(h ((receiver_match i).mpr h'))))]
  refine ⟨τ,?_⟩
  intro a b
  by_cases ap : a=p
  · subst a
    by_cases bp : b=p
    · subst b; rw [h₀,gl,hl]
    · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq bp
      rw [h₀,hs]
      exact eqOut i
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ap
    by_cases bp : b=p
    · subst b
      rw [h₀,no_incoming_to_tail gt pt,no_incoming_to_tail ht qt]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq bp
      rw [hs,hs]
      exact hσ i j

theorem reconstruct_of_missing_degree {G H : Graph (n+1)} {k : ℕ}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    {p : Fin (n+1)} (positive : 0<k) (bound : k≤outdeg G p)
    (missing : ∀ v,outdeg G v≠k) (all : ∀ v∈Recv G,G p v=true) : Iso G H := by
  have pt : p∈tails G := tail_mem.mpr (by omega)
  have cap : outdeg G p≤n := indeg_le (transpose G) p
  exact reconstruct hn deck gl gt pt all (spot_if_missing positive bound (bound.trans cap) missing)

theorem reconstruct_when_no_degree_one {G H : Graph (n+1)}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    {p : Fin (n+1)} (pt : p∈tails G) (no : ∀ v,outdeg G v≠1)
    (all : ∀ v∈Recv G,G p v=true) : Iso G H :=
  reconstruct_of_missing_degree hn deck gl gt (by decide : 0<1)
    (Nat.one_le_of_lt (tail_mem.mp pt)) no all

theorem reconstruct_with_more_receivers {G H : Graph (n+1)}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    {p : Fin (n+1)} (pt : p∈tails G) (abundance : (tails G).card<(Recv G).card)
    (all : ∀ v∈Recv G,G p v=true) : Iso G H := by
  classical
  have eq := fan_count gt pt all
  have gap : ∃ k,0<k ∧ k≤outdeg G p ∧ (∀ v,outdeg G v≠k) := by
    by_contra! contra
    let D := (tails G).image (outdeg G)
    have sub : Icc 1 (outdeg G p)⊆D := by
      intro k hk
      obtain ⟨low,high⟩ := mem_Icc.mp hk
      obtain ⟨v,hv⟩ := contra k low high
      exact mem_image.mpr ⟨v,tail_mem.mpr (by rw [hv]; omega),hv⟩
    have d := card_le_card sub
    rw [Nat.card_Icc] at d
    have t : D.card≤(tails G).card := card_image_le
    omega
  obtain ⟨k,lo,hi,no⟩ := gap
  exact reconstruct_of_missing_degree hn deck gl gt lo hi no all

/-- Two universal emitters make their cards recognizable even if every
positive degree below their outdegree occurs. Every receiver has at least
two incoming arcs from the top degree class. -/
theorem reconstruct_with_two_universal_emitters {G H : Graph (n+1)}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    {p q : Fin (n+1)} (pt : p∈tails G) (qt : q∈tails G) (ne : p≠q)
    (allP : ∀ v∈Recv G,G p v=true) (allQ : ∀ v∈Recv G,G q v=true) : Iso G H := by
  apply reconstruct hn deck gl gt pt allP
  intro r rr bad
  let d := outdeg G p
  have pos : 0<d := tail_mem.mp pt
  have cap : d≤n := indeg_le (transpose G) p
  let j : Fin (n+1) := ⟨d-1,by omega⟩
  have je : j.val+1=d := by dsimp [j]; omega
  have same : outdeg G q=d := (fan_count gt qt allQ).trans (fan_count gt pt allP).symm
  have sub : ({p,q}:Finset (Fin (n+1)))⊆
      univ.filter (fun v=>G v r=true ∧ outdeg G v=j.val+1) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,allP r rr,je.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,allQ r rr,same.trans je.symm⟩))
  have two := card_le_card sub
  rw [card_pair ne] at two
  change 2≤headCode G r j at two
  have single := congrFun bad j
  rw [tailCode,je,if_pos (le_refl _)] at single
  omega

private def targets : Fin 11 → List (Fin 11) :=
  ![[6,7,8,9,10],[6,7,8,9],[6,7,8],[6,7,8],[6,7],[8,9],[],[],[],[],[]]

def exampleGraph : Graph 11 := fun u v=>decide (v∈targets u)

theorem example_no_separated_sink :
    ¬∃ p,DagSeparatedSink.SeparatedSink exampleGraph p := by
  unfold DagSeparatedSink.SeparatedSink
  decide +kernel

theorem example_reconstruct {H : Graph 11} (deck : SameDeck exampleGraph H) :
    Iso exampleGraph H := by
  refine reconstruct_when_no_degree_one (by decide : 4≤10) deck ?_ ?_ (p:=0) ?_ ?_ ?_
  · unfold Loopless; decide
  · unfold NoTwoStep; decide +kernel
  · decide
  · decide
  · decide +kernel

#print axioms example_reconstruct
#print axioms reconstruct_with_two_universal_emitters
#print axioms reconstruct_with_more_receivers
#print axioms reconstruct
#print axioms reconstruct_of_missing_degree
end DagUniversalEmitter
