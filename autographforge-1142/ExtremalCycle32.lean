import Extremal32
import FivePort

namespace CubicExtremalCut
open Finset SimpleGraph CubicCutQuotient CubicOddDeficiency CubicLocalCut
open scoped Sym2

set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem connected_spanning_tree_deletion {W : Type*} [Finite W]
    (Q : SimpleGraph W) (conn : Q.Connected) {r : ℕ}
    (size : Nat.card Q.edgeSet+1=Nat.card W+r) :
    ∃ B : Set (Sym2 W), B⊆Q.edgeSet ∧ B.ncard=r ∧ (Q.deleteEdges B).IsTree := by
  classical
  let : Fintype W := Fintype.ofFinite _
  obtain ⟨T,le,tr⟩ := conn.exists_isTree_le
  have E := (isTree_iff_connected_and_card.mp tr).2
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←edgeFinset_card] at E
  have Z : Q.edgeFinset.card+1=Fintype.card W+r := by
    simpa only [Nat.card_eq_fintype_card,edgeFinset_card] using size
  have c := card_sdiff_add_card_eq_card (edgeFinset_mono le)
  have eq : (Q.edgeFinset\T.edgeFinset).card=r := by omega
  refine ⟨Q.edgeSet\T.edgeSet,Set.sdiff_subset,?_,?_⟩
  · have coe : ((Q.edgeFinset\T.edgeFinset : Finset (Sym2 W)) : Set (Sym2 W))=Q.edgeSet\T.edgeSet := by simp
    rw [←coe,Set.ncard_coe_finset,eq]
  · rwa [deleteEdges_sdiff_eq_of_le le]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem quotient_cycle_rank32 (hG : ∀u,G.degree u=3) (conn : G.Connected)
    {m : ℕ} (hm : 0<m) {S : Set V} (hs : Shape32 G m S)
    (ord : Fintype.card V=30*m+2) (notSmall : S.ncard≠2*m-1) :
    let Q := Collapse G (cutMap G S)
    ∃ B : Set (Sym2 (Quot G S)), B⊆Q.edgeSet ∧
      B.ncard=(if S.ncard=2*m then 1 else 2) ∧ (Q.deleteEdges B).IsTree := by
  classical
  let : Fintype S := Fintype.ofFinite _
  let : Fintype (CC G S) := Fintype.ofFinite _
  let : Finite (Quot G S) := by change Finite (S ⊕ CC G S); infer_instance
  let Q := Collapse G (cutMap G S)
  have c : Q.Connected := collapse_connected conn (cutMap_surjective G S)
  have p := five_portraits G hm hs ord
  dsimp only at p
  have noFive : pieceCount G S 5=0 := by
    simp only [notSmall,false_and,false_or,Prod.mk.injEq] at p
    rcases p with h|h <;> exact h.2.1
  have no5 (i : CC G S) : (region G S i).card≠5 := by
    intro e
    unfold pieceCount at noFive
    rw [Set.ncard_eq_zero (Set.toFinite _)] at noFive
    exact (Set.eq_empty_iff_forall_notMem.mp noFive i) e
  have E : Nat.card Q.edgeSet=3*S.ncard :=
    quotient_card_edges G hG S hs.independent (fun z=>by
      rcases hs.pieces z with ⟨sz,_⟩|⟨_,r⟩
      · exact Or.inl (sz.resolve_right (no5 z))
      · exact Or.inr r)
  have qo : Nat.card (Quot G S)=S.ncard+(S.ncard+2*m) := by
    rw [Nat.card_sum,Nat.card_coe_set_eq,hs.count]
  apply connected_spanning_tree_deletion Q c
  rw [E,qo]
  rcases hs.cutSize with h|h|h
  · exact (notSmall h).elim
  · simp [h]; omega
  · have diff : S.ncard≠2*m := by omega
    rw [if_neg diff]
    omega

#print axioms quotient_cycle_rank32
end CubicExtremalCut
