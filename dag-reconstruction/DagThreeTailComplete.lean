import DagThreeTailPair

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open DagLeafTails DagThreeTailModel DagThreeTailPair

namespace DagThreeTailComplete
set_option maxHeartbeats 8000000

theorem reconstruct {G H : Graph (n+1)} (hn : 3≤n)
    (hd : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (card : (tails G).card≤3) : Iso G H := by
  by_cases small : n=3
  · subst n
    exact reconstruct_noTwoStep_four hd gl gt
  have h4 : 4≤n := by omega
  by_cases noLow : ∀ v,outdeg G v≠1
  · exact reconstruct_at_most_three_tails hn hd gl gt noLow card
  · by_cases heavy : HeavyDistinct G
    · exact DagLeafTails.reconstruct hn hd gl gt heavy
    · push Not at noLow
      obtain ⟨l,lo⟩ := noLow
      unfold HeavyDistinct at heavy
      push Not at heavy
      obtain ⟨a,b,hi,e,ab⟩ := heavy
      have ae : a≠l := by
        intro eq
        rw [eq,lo] at hi
        omega
      have be : b≠l := by
        intro eq
        rw [eq,lo] at e
        omega
      let S : Finset (Fin (n+1)) := {a,b,l}
      have size : S.card=3 := by
        rw [show S={a,b,l} from rfl,card_insert_of_notMem (by simp [ab,ae]),card_pair be]
      have subset : S⊆tails G := by
        intro x hx
        simp only [S,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl
        · exact tail_mem.mpr (by omega)
        · exact tail_mem.mpr (by omega)
        · exact tail_mem.mpr (by omega)
      have ts : tails G={a,b,l} := (eq_of_subset_of_card_le subset (by omega)).symm
      exact reconstruct_pair h4 hd gl gt ⟨a,b,l,ab,ae,be,ts,rfl,e.symm,lo,hi⟩

theorem reconstruct_dual {G H : Graph (n+1)} (hn : 3≤n)
    (hd : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (card : (tails (transpose G)).card≤3) : Iso G H :=
  transpose_iso (reconstruct hn (transpose_deck hd) gl (fun _ _ _ a b=>gt _ _ _ b a) card)

#print axioms reconstruct
#print axioms reconstruct_dual
end DagThreeTailComplete
