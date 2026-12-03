import DagRepeatedPairRestore

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open DagDegreeSignatures DagLeafTails DagRepeatedPair DagBiDegreeSignatures
open private signature_matched from DagSeparatedSink
open private dup_transfer from DagRepeatedPair
open scoped BigOperators

namespace DagRepeatedPairDualGap
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

private theorem slot_from_in_gap {G H : Graph (n+1)} {d k : ℕ}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (hl : Loopless H) (ht : NoTwoStep H) (T : Duplicate G d)
    (k0 : 0<k) (kd : k≤d) (missing : ∀ v,indeg G univ v≠k)
    {q : Fin (n+1)} (same : Iso (card G T.b) (card H q)) :
    outdeg H q=d := by
  have p : T.b∈tails G := tail_mem.mpr (by rw [T.db]; have := T.hi; omega)
  have zi : indeg G univ T.b=0 := indeg_zero_iff.mpr (fun v _ _=>no_incoming_to_tail gt p v)
  have sig := signature_matched hn deck same
  have endg := congrArg (fun f : Fin (n+1)→ℕ=>∑ j,f j) sig
  rw [signature_sum gl,signature_sum hl,zi,add_zero,T.db] at endg
  by_cases hr : q∈tails H
  · have zz : indeg H univ q=0 := indeg_zero_iff.mpr
      (fun v _ _=>no_incoming_to_tail ht hr v)
    omega
  · have z : outdeg H q=0 := by have := mt tail_mem.mpr hr; omega
    have hi : indeg H univ q=d := by omega
    have cp : T.b∉tails (transpose G) := by
      rw [tail_mem]
      change ¬0<indeg G univ T.b
      omega
    have cq : q∈tails (transpose H) := by
      rw [tail_mem]
      change 0<indeg H univ q
      have := T.hi
      omega
    have ht' : NoTwoStep (transpose H) := fun x y z hxy hyz=>ht z y x hyz hxy
    have tt := signature_matched hn (transpose_deck deck) (flip_card_iso T.b q same)
    rw [signature_receiver (G:=transpose G) gl cp,signature_tail ht' cq] at tt
    change headCode (transpose G) T.b=tailCode (indeg H univ q) at tt
    rw [hi] at tt
    have cap : d≤n := T.da ▸ indeg_le (transpose G) T.a
    let j : Fin (n+1) := ⟨k-1,by omega⟩
    have je : j.val+1=k := by dsimp [j]; omega
    have zz : headCode (transpose G) T.b j=0 := by
      unfold headCode
      change (univ.filter (fun v=>transpose G v T.b=true ∧ indeg G univ v=j.val+1)).card=0
      simp [je,missing]
    have bad := congrFun tt j
    rw [zz,tailCode,je,if_pos kd] at bad
    omega

/-- A missing positive indegree at most the duplicated outdegree also
distinguishes that emitter deletion from every receiver deletion. -/
theorem reconstruct_in_gap {G H : Graph (n+1)} {d k : ℕ}
    (hn : 4≤n) (deck : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (T : Duplicate G d) (k0 : 0<k) (kd : k≤d) (missing : ∀ v,indeg G univ v≠k) :
    Iso G H := by
  have hl := loopless_deck (by omega : 0<n) deck gl
  have ht := noTwoStep_deck (by omega) deck gt
  obtain ⟨π,mate⟩ := deck
  let sameDeck : SameDeck G H := ⟨π,mate⟩
  let q := π T.b
  have qdeg := slot_from_in_gap hn sameDeck gl gt hl ht T k0 kd missing (mate T.b)
  obtain ⟨ρ,hρ⟩ := full_outdegree_equiv hn sameDeck
  obtain ⟨U,uq⟩ := dup_transfer T ρ hρ qdeg
  have h : Iso (card G T.b) (card H U.b) := by rw [uq]; exact mate T.b
  obtain ⟨τ,hτ⟩ := h
  obtain ⟨e,he⟩ := refined_receivers hn sameDeck gl gt ht T U (cardIso τ hτ)
  exact DagRepeatedPairRestore.from_refined hn sameDeck gl gt hl ht T U e he

#print axioms reconstruct_in_gap
end DagRepeatedPairDualGap
