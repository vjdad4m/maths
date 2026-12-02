import FivePortBridges
import CubicNearComplete

/-! Exact bridge counts across all three first edge-cover extremal orders
without assuming planarity. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicLocalCut CubicAttachment CubicCutQuotient MatchingTotal CubicOddDeficiency SharpCoverTranslation
open scoped Sym2 Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cubic_near_no_internal_bridges (cub : ∀u,G.degree u=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {m r : ℕ} {S : Set V} (hs : CubicNear G m r S) (c : CC G S) :
    NoBridges (G.induce ((region G S c) : Set V)) := by
  rcases hs.pieces c with ⟨sz,three⟩|⟨sz,one⟩
  · rcases sz with sz|sz
    · exact singleton_region_has_no_bridges G _ sz
    · exact five_port_no_bridge G cub tri sz three
  · exact triangle_free_small_leaf_no_bridge G cub tri one (by rcases sz with sz|sz|sz <;> omega)

theorem cubic_near_tree_bridges (cub : ∀u,G.degree u=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {m r : ℕ} (hm : 0<m) {S : Set V} (hs : CubicNear G m r S) (small : S.ncard=2*m-1) :
    bridgeCount G=6*m-3 := by
  classical
  have O : Nat.card (Quot G S)=3*S.ncard+1 := by
    rw [Nat.card_sum,Nat.card_coe_set_eq,hs.count]
    omega
  have inj := tree_cut_injective_of_count G cub S hs.independent (hs.smallTree small) O
  have zero : (G.edgeFinset.filter fun e=>MeetCut S e ∧ ¬UniqueProjection G S e)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨ed,hit,bad⟩ := mem_filter.mp he
    exact bad (inj e (mem_filter.mpr ⟨ed,hit⟩))
  have C := tree_cut_bridge_count G cub S hs.independent (hs.smallTree small)
      (fun _ _ na nb ab=>internal_edge_is_not_bridge G S (cubic_near_no_internal_bridges G cub tri hs) na nb ab)
  rw [zero,card_empty,add_zero] at C
  omega

def FundamentalMember {W : Type*} (Q : SimpleGraph W) (D : Set (Sym2 W)) (e : Sym2 W) : Prop :=
  e∈D ∨ ∃ (a b : W) (w : (Q.deleteEdges D).Walk a b),s(a,b)∈D ∧ Q.Adj a b ∧ w.IsPath ∧ e∈w.edges

def CutBridgeProfile (S : Set V) (r : ℕ) : Prop :=
  let _ := quotientFintype G S
  let Q := Collapse G (cutMap G S)
  ∃ (D : Set (Sym2 (Quot G S))),
    D⊆Q.edgeSet ∧ D.ncard=r ∧ (Q.deleteEdges D).IsTree ∧
    bridgeCount G + (Q.edgeFinset.filter (FundamentalMember Q D)).card = 3*S.ncard

theorem cubic_near_exact_bridge_profile (cub : ∀u,G.degree u=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) (conn : G.Connected)
    {m r : ℕ} (hm : 0<m) (hr : r≤2) {S : Set V} (hs : CubicNear G m r S)
    (ord : Fintype.card V=24*m-2+2*r) :
    CutBridgeProfile G S (S.ncard+1-2*m) := by
  classical
  let : Fintype (Quot G S) := quotientFintype G S
  let Q := Collapse G (cutMap G S)
  obtain ⟨D,sub,sz,tree⟩ := cubic_quotient_rank G cub conn hm hr hs ord
  by_cases sm : S.ncard=2*m-1
  · refine ⟨∅,Set.empty_subset _,?_,?_,?_⟩
    · simp [Set.ncard_empty,sm]; omega
    · simpa only [Q,deleteEdges_empty] using hs.smallTree sm
    · have h := cubic_near_tree_bridges G cub tri hm hs sm
      change bridgeCount G + (Q.edgeFinset.filter (FundamentalMember Q ∅)).card=3*S.ncard
      have empty : (Q.edgeFinset.filter (FundamentalMember Q ∅))=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e h
        rcases (mem_filter.mp h).2 with none|⟨a,b,w,none,_⟩ <;> exact none
      rw [empty,card_empty,add_zero]
      rw [h,sm]
      omega
  have budget := cubic_near_budget G hm hs ord
  have B := hs.cutSize.1
  have noFive : pieceCount G S 5=0 := by omega
  have no5 (i : CC G S) : (region G S i).card≠5 := by
    intro e
    unfold pieceCount at noFive
    rw [Set.ncard_eq_zero (Set.toFinite _)] at noFive
    exact (Set.eq_empty_iff_forall_notMem.mp noFive i) e
  have pieces (c : CC G S) : (region G S c).card=1∨crossing G (region G S c)=1 := by
    rcases hs.pieces c with ⟨sizes,_⟩|⟨_,q⟩
    · exact Or.inl (sizes.resolve_right (no5 c))
    · exact Or.inr q
  have trans := bridge_count_quotient G S hs.independent pieces
    (fun _ _ na nb ab=>internal_edge_is_not_bridge G S (cubic_near_no_internal_bridges G cub tri hs) na nb ab)
  have E : Q.edgeFinset.card=3*S.ncard := by
    have e : Nat.card Q.edgeSet=3*S.ncard := quotient_card_edges G cub S hs.independent pieces
    rwa [Nat.card_eq_fintype_card,←edgeFinset_card] at e
  refine ⟨D,sub,sz,tree,?_⟩
  rw [trans,←E]
  change bridgeCount Q + (Q.edgeFinset.filter (FundamentalMember Q D)).card = Q.edgeFinset.card
  have E' : Q.edgeFinset.filter (FundamentalMember Q D) =
      Q.edgeFinset.filter (fun e => e∈D ∨ ∃ (a b : Quot G S) (w : (Q.deleteEdges D).Walk a b),
        s(a,b)∈D ∧ Q.Adj a b ∧ w.IsPath ∧ e∈w.edges) := by
    ext e
    simp only [mem_filter]
    constructor
    · exact fun ⟨a,b⟩=>⟨a,b⟩
    · exact fun ⟨a,b⟩=>⟨a,b⟩
  rw [E']
  exact bridge_count_plus_fundamental Q tree

theorem cubic_near_extremal_bridges (cub : ∀u,G.degree u=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) (conn : G.Connected)
    {m r : ℕ} (hm : 0<m) (hr : r≤2) (ord : Fintype.card V=24*m-2+2*r)
    (low : (∃ E : Family V,EdgeCover G E ∧ E.card=13*m-1+r) ∧
       ∀ E : Family V,EdgeCover G E → 13*m-1+r≤E.card) :
    ∃ S : Set V,CubicNear G m r S ∧ CutBridgeProfile G S (S.ncard+1-2*m) := by
  obtain ⟨S,hs⟩ := (cubic_near_characterized G cub conn tri hm hr ord).mp low
  exact ⟨S,hs,cubic_near_exact_bridge_profile G cub tri conn hm hr hs ord⟩

#print axioms cubic_near_tree_bridges
#print axioms cubic_near_exact_bridge_profile
#print axioms cubic_near_extremal_bridges
end CubicExtremalCut
