import UnicyclicBridgeFormula
import ShortLeafBridges

/-! Exact bridge counts in both planar order-30m equality branches. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicLocalCut CubicAttachment CubicCutQuotient MatchingTotal CubicOddDeficiency
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem shape30_small_bridges (cub : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} {S : Set V} (hs : Shape30 G m S) (small : S.ncard=2*m-1)
    (tree : (Collapse G (cutMap G S)).IsTree) :
    bridgeCount G=3*(2*m-1) := by
  have profiles (c : CC G S) : NoBridges (G.induce ((region G S c) : Set V)) := by
    rcases hs.pieces c with ⟨sz,_⟩|⟨sz,one⟩
    · exact singleton_region_has_no_bridges G _ sz
    · exact planar_small_leaf_no_bridge G cub tri plane one (by rcases sz with sz|sz <;> omega)
  have e := bridge_count_tree_cut G cub S hs.independent
    (fun c=>(hs.pieces c).imp And.left And.right) tree
    (fun _ _ na nb ab=>internal_edge_is_not_bridge G S profiles na nb ab)
  rwa [small] at e

theorem shape30_large_bridges (cub : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G) (conn : G.Connected)
    {m : ℕ} (hm : 0<m) {S : Set V} (hs : Shape30 G m S) (large : S.ncard=2*m) :
    let Q := Collapse G (cutMap G S)
    ∃ (a b : Quot G S) (p : (Q.deleteEdges {s(a,b)}).Walk a b),
      Q.Adj a b ∧ (Q.deleteEdges {s(a,b)}).IsTree ∧ p.IsPath ∧
        bridgeCount G+(p.length+1)=6*m := by
  classical
  let : Fintype (Quot G S) := quotientFintype G S
  let Q := Collapse G (cutMap G S)
  have profiles (c : CC G S) : NoBridges (G.induce ((region G S c) : Set V)) := by
    rcases hs.pieces c with ⟨sz,_⟩|⟨sz,one⟩
    · exact singleton_region_has_no_bridges G _ sz
    · exact planar_small_leaf_no_bridge G cub tri plane one (by rcases sz with sz|sz <;> omega)
  have p := bridge_count_quotient G S hs.independent
    (fun c=>(hs.pieces c).imp And.left And.right)
    (fun _ _ na nb ab=>internal_edge_is_not_bridge G S profiles na nb ab)
  have E : Q.edgeFinset.card=6*m := by
    have e : Nat.card Q.edgeSet=3*S.ncard :=
      quotient_card_edges G cub S hs.independent (fun z=>(hs.pieces z).imp And.left And.right)
    rw [large] at e
    rw [Nat.card_eq_fintype_card,←edgeFinset_card] at e
    omega
  obtain ⟨_,e,he,tree⟩ := large_quotient_unicyclic G cub conn hm hs large
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨w,hw,_⟩ := tree.existsUnique_path a b
    have F := unicyclic_bridge_formula Q (Q.mem_edgeSet.mp he) tree hw
    exact ⟨a,b,w,(Q.mem_edgeSet.mp he),tree,hw,by rw [p]; exact F.trans E⟩

#print axioms shape30_small_bridges
#print axioms shape30_large_bridges
end CubicExtremalCut
