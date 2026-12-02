import PlanarThirdBridges
import RepeatedLifts

/-! No internal edge of a five-vertex three-exit piece is a bridge. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicLocalCut CubicAttachment CubicCutQuotient MatchingTotal CubicOddDeficiency
open scoped Sym2 Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem five_port_no_bridge (cub : ∀u,G.degree u=3)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    {A : Finset V} (sz : A.card=5) (cross : crossing G A=3) :
    NoBridges (G.induce (A : Set V)) := by
  classical
  obtain ⟨a,aA,b,bA,ab,K,_⟩ := five_is_complete_two_three G cub tri sz cross
  let V' := (A : Set V)
  let H := G.induce V'
  let a' : V' := ⟨a,aA⟩
  let b' : V' := ⟨b,bA⟩
  have K' (x y : V') : H.Adj x y ↔
      ((x=a'∨x=b')∧y≠a'∧y≠b')∨((y=a'∨y=b')∧x≠a'∧x≠b') := by
    change G.Adj x.val y.val ↔ _
    simpa [Subtype.ext_iff,a',b'] using K x.val x.prop y.val y.prop
  have ab' : a'≠b' := fun e=>ab (congrArg Subtype.val e)
  have getY (v : V') :
      ∃ y : V', y≠a' ∧ y≠b' ∧ y≠v := by
    let T := ({a',b',v} : Finset V')
    have t : T.card≤3 := by
      unfold T
      calc
        #({a', b', v} : Finset V') ≤ #({b',v} : Finset V')+1 := card_insert_le a' {b',v}
        _ ≤ 3 := by have h := card_insert_le b' {v}; simp at h; omega
    have q : Fintype.card V'=5 := (Fintype.card_coe A).trans sz
    have ex : ∃ y : V',y∉T := by
      by_contra! h
      have eq := eq_univ_of_forall h
      rw [eq,card_univ,q] at t
      omega
    obtain ⟨y,hy⟩ := ex
    exact ⟨y,by simpa [T] using hy⟩
  have path (u z v : V') (uz : u≠z)
      (zCore : z=a'∨z=b') (vA : v≠a') (vB : v≠b')
      (uCore : u=a'∨u=b') : ¬ H.IsBridge s(u,v) := by
    obtain ⟨y,yA,yB,yv⟩ := getY v
    intro br
    apply br
    have e1 : (H.deleteEdges {s(u,v)}).Adj u y := by
      refine deleteEdges_adj.mpr ⟨(K' _ _).mpr (Or.inl ⟨uCore,yA,yB⟩),?_⟩
      intro h
      rcases (Sym2.mk_eq_mk_iff (p:=(u,y)) (q:=(u,v))).mp (Set.mem_singleton_iff.mp h) with l|r
      · exact yv (congrArg Prod.snd l)
      · exact yv ((congrArg Prod.snd r).trans (congrArg Prod.fst r))
    have e2 : (H.deleteEdges {s(u,v)}).Adj y z := by
      refine deleteEdges_adj.mpr ⟨(K' _ _).mpr (Or.inr ⟨zCore,yA,yB⟩),?_⟩
      intro h
      rcases (Sym2.mk_eq_mk_iff (p:=(y,z)) (q:=(u,v))).mp (Set.mem_singleton_iff.mp h) with l|r
      · exact uCore.elim (fun d=>yA ((congrArg Prod.fst l).trans d))
          (fun d=>yB ((congrArg Prod.fst l).trans d))
      · exact uz (congrArg Prod.snd r).symm
    have e3 : (H.deleteEdges {s(u,v)}).Adj z v := by
      refine deleteEdges_adj.mpr ⟨(K' _ _).mpr (Or.inl ⟨zCore,vA,vB⟩),?_⟩
      intro h
      rcases (Sym2.mk_eq_mk_iff (p:=(z,v)) (q:=(u,v))).mp (Set.mem_singleton_iff.mp h) with l|r
      · exact uz (congrArg Prod.fst l).symm
      · exact zCore.elim (fun e=>vA ((congrArg Prod.fst r).symm.trans e))
          (fun e=>vB ((congrArg Prod.fst r).symm.trans e))
    exact e1.reachable.trans (e2.reachable.trans e3.reachable)
  have fromCore {x y : V'} (core : x=a'∨x=b') (tr : y≠a'∧y≠b') :
      ¬H.IsBridge s(x,y) := by
    rcases core with rfl|rfl
    · exact path a' b' y ab' (Or.inr rfl) tr.1 tr.2 (Or.inl rfl)
    · exact path b' a' y ab'.symm (Or.inl rfl) tr.1 tr.2 (Or.inr rfl)
  intro x y xy
  rcases (K' x y).mp xy with ⟨c,h⟩|⟨c,h⟩
  · exact fromCore c h
  · rw [Sym2.eq_swap]
    exact fromCore c h

theorem shape32_small_bridge_edges (cub : ∀x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} {S : Set V} (hs : Shape32 G m S) (small : S.ncard=2*m-1) :
    (G.edgeFinset.filter G.IsBridge) =
      (G.edgeFinset.filter fun e => MeetCut S e ∧ UniqueProjection G S e) := by
  classical
  have profiles (c : CC G S) : NoBridges (G.induce ((region G S c) : Set V)) := by
    rcases hs.pieces c with ⟨sz,three⟩|⟨sz,one⟩
    · rcases sz with sz|sz
      · exact singleton_region_has_no_bridges G _ sz
      · exact five_port_no_bridge G cub tri sz three
    · exact planar_small_leaf_no_bridge G cub tri plane one (by rcases sz with sz|sz|sz <;> omega)
  exact tree_cut_bridge_edges G S hs.independent (hs.smallTree small)
    (fun _ _ na nb ab=>internal_edge_is_not_bridge G S profiles na nb ab)

theorem shape32_small_bridge_count (cub : ∀u,G.degree u=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} {S : Set V} (hs : Shape32 G m S) (small : S.ncard=2*m-1) :
    bridgeCount G + (G.edgeFinset.filter fun e=>MeetCut S e ∧ ¬UniqueProjection G S e).card =
      3*(2*m-1) := by
  classical
  have profiles (c : CC G S) : NoBridges (G.induce ((region G S c) : Set V)) := by
    rcases hs.pieces c with ⟨sz,three⟩|⟨sz,one⟩
    · rcases sz with sz|sz
      · exact singleton_region_has_no_bridges G _ sz
      · exact five_port_no_bridge G cub tri sz three
    · exact planar_small_leaf_no_bridge G cub tri plane one (by rcases sz with sz|sz|sz <;> omega)
  have e := tree_cut_bridge_count G cub S hs.independent (hs.smallTree small)
    (fun _ _ na nb ab=>internal_edge_is_not_bridge G S profiles na nb ab)
  rwa [small] at e

theorem shape32_small_exact_bridge_count (cub : ∀u,G.degree u=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} (hm : 0<m) {S : Set V} (hs : Shape32 G m S) (small : S.ncard=2*m-1) :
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
  have C := shape32_small_bridge_count G cub tri plane hs small
  rw [zero,card_empty,add_zero] at C
  omega

#print axioms shape32_small_exact_bridge_count
#print axioms shape32_small_bridge_count
#print axioms five_port_no_bridge
#print axioms shape32_small_bridge_edges
end CubicExtremalCut
