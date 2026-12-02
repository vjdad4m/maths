import PlanarSecondBridges
import FundamentalCycles
import ExtremalCycle32

/-! For the large cut branches at order 30m+2, every bridge is detected
in the quotient and the exact deficit is the union of the fundamental cycles. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicLocalCut CubicAttachment CubicCutQuotient MatchingTotal CubicOddDeficiency
open scoped Sym2 Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem shape32_large_bridges (cub : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G) (conn : G.Connected)
    {m : ℕ} (hm : 0<m) {S : Set V} (hs : Shape32 G m S)
    (ord : Fintype.card V=30*m+2) (notSmall : S.ncard≠2*m-1) :
    let _ := quotientFintype G S
    let Q := Collapse G (cutMap G S)
    ∃ (D : Set (Sym2 (Quot G S))), D⊆Q.edgeSet ∧
      D.ncard=(if S.ncard=2*m then 1 else 2) ∧ (Q.deleteEdges D).IsTree ∧
      bridgeCount G + (Q.edgeFinset.filter fun e => e∈D ∨
        ∃ (a b : Quot G S) (w : (Q.deleteEdges D).Walk a b),
          s(a,b)∈D ∧ Q.Adj a b ∧ w.IsPath ∧ e∈w.edges).card = 3*S.ncard := by
  classical
  let : Fintype (Quot G S) := quotientFintype G S
  let Q := Collapse G (cutMap G S)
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
  have pieces (c : CC G S) : (region G S c).card=1∨crossing G (region G S c)=1 := by
    rcases hs.pieces c with ⟨sz,_⟩|⟨_,r⟩
    · exact Or.inl (sz.resolve_right (no5 c))
    · exact Or.inr r
  have profiles (c : CC G S) : NoBridges (G.induce ((region G S c) : Set V)) := by
    rcases hs.pieces c with ⟨sz,_⟩|⟨sz,one⟩
    · exact singleton_region_has_no_bridges G _ (sz.resolve_right (no5 c))
    · exact planar_small_leaf_no_bridge G cub tri plane one (by rcases sz with sz|sz|sz <;> omega)
  have trans := bridge_count_quotient G S hs.independent pieces
    (fun _ _ na nb ab=>internal_edge_is_not_bridge G S profiles na nb ab)
  have E : Q.edgeFinset.card=3*S.ncard := by
    have e : Nat.card Q.edgeSet=3*S.ncard := quotient_card_edges G cub S hs.independent pieces
    rwa [Nat.card_eq_fintype_card,←edgeFinset_card] at e
  obtain ⟨D,sub,sz,tree⟩ := quotient_cycle_rank32 G cub conn hm hs ord notSmall
  refine ⟨D,sub,sz,tree,?_⟩
  rw [trans,←E]
  exact bridge_count_plus_fundamental Q tree

#print axioms shape32_large_bridges
end CubicExtremalCut
