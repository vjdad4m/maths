import QuotientBridges
import PieceBypass
import CubicNearComplete

/-! The exact number of bridges in the first extremal cubic orders. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicCutQuotient CubicOddDeficiency CubicLocalCut
open CubicAttachment MatchingTotal SharpCoverTranslation
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def NoBridges {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b,G.Adj a b→¬G.IsBridge s(a,b)

theorem no_bridge_in_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {a b : W} (nb : ¬H.IsBridge s(a,b)) : ¬G.IsBridge s(f a,f b) := by
  classical
  intro be
  apply nb
  intro r
  let e : (H.deleteEdges {s(a,b)}) →g (G.deleteEdges {s(f a,f b)}) :=
    ⟨f,fun {x y} adj=>by
      obtain ⟨hx,hy⟩ := deleteEdges_adj.mp adj
      refine deleteEdges_adj.mpr ⟨f.map_rel_iff.mpr hx,?_⟩
      intro q
      have z := (Sym2.mk_eq_mk_iff (p:=(f x,f y)) (q:=(f a,f b))).mp (Set.mem_singleton_iff.mp q)
      apply hy
      apply Set.mem_singleton_iff.mpr
      apply (Sym2.mk_eq_mk_iff (p:=(x,y)) (q:=(a,b))).mpr
      rcases z with l|r
      · exact Or.inl (Prod.ext (f.injective (congrArg Prod.fst l)) (f.injective (congrArg Prod.snd l)))
      · exact Or.inr (Prod.ext (f.injective (congrArg Prod.fst r)) (f.injective (congrArg Prod.snd r)))⟩
  exact be (r.map e)

theorem no_bridge_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (nb : NoBridges H) : NoBridges G := by
  intro a b ab
  have E := no_bridge_in_embedding f.symm.toEmbedding
    (nb (f a) (f b) (f.map_rel_iff.mpr ab))
  change ¬G.IsBridge s(f.symm (f a),f.symm (f b)) at E
  simpa only [f.symm_apply_apply] using E

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem singleton_region_has_no_bridges (A : Finset V) (size : A.card=1) :
    NoBridges (G.induce (A : Set V)) := by
  obtain ⟨x,eq⟩ := card_eq_one.mp size
  intro a b edge
  have na := a.prop
  have nb := b.prop
  change a.val∈A at na
  change b.val∈A at nb
  have xA : a.val=x := mem_singleton.mp (Eq.mp (congrArg (fun T=>a.val∈T) eq) na)
  have xB : b.val=x := mem_singleton.mp (Eq.mp (congrArg (fun T=>b.val∈T) eq) nb)
  exact (edge.ne (Subtype.ext (xA.trans xB.symm))).elim

theorem internal_edge_is_not_bridge (S : Set V)
    (profile : ∀ c : CC G S,NoBridges (G.induce ((region G S c) : Set V)))
    {a b : V} (na : a∉S) (nb : b∉S) (ab : G.Adj a b) : ¬G.IsBridge s(a,b) := by
  let x : (Deleted G S).verts := ⟨a,⟨by simp,na⟩⟩
  let c := (Deleted G S).coe.connectedComponentMk x
  have aC : a∈region G S c := (region_spec G S _ _).mpr ⟨x,by simp [c],rfl⟩
  have bC := region_near G S c aC nb ab
  let A := region G S c
  let u : (A : Set V) := ⟨a,aC⟩
  let v : (A : Set V) := ⟨b,bC⟩
  exact no_bridge_in_embedding (SimpleGraph.Embedding.induce (A : Set V)) (profile c u v ab)

theorem planar_first_bridges_of_shape (hG : ∀u,G.degree u=3)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} (hm : 0<m) {S : Set V} (hs : Shape G m S) :
    bridgeCount G=6*m-3 := by
  have profile (c : CC G S) : NoBridges (G.induce ((region G S c) : Set V)) := by
    rcases hs.pieces c with ⟨sz,_⟩|⟨sz,_⟩
    · exact singleton_region_has_no_bridges G _ sz
    · obtain ⟨f⟩ := NinePort.extremal_piece_is_cube G hG tri plane hs c sz
      exact no_bridge_iso f (fun _ _=>Bypassp19.none)
  have e := bridge_count_tree_cut G hG S hs.independent
    (fun c=>(hs.pieces c).imp And.left And.right) hs.tree
    (fun _ _ na nb ab=>internal_edge_is_not_bridge G S profile na nb ab)
  rw [hs.cutSize] at e
  omega

theorem planar_first_extremal_bridges (hG : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m-2)
    (low : ∀ E : Family V,EdgeCover G E→16*m-1≤E.card) :
    bridgeCount G=6*m-3 := by
  obtain ⟨S,hs⟩ := (characterize G hG conn tri plane hm ord).mp low
  exact planar_first_bridges_of_shape G hG tri plane hm hs

theorem cubic_first_extremal_bridges (hG : ∀u,G.degree u=3) (conn : G.Connected)
    (tri : ∀ u v w,G.Adj u v → G.Adj u w → ¬G.Adj v w)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=24*m-2)
    (low : (∃ E : Family V,EdgeCover G E ∧ E.card=13*m-1) ∧
       ∀ E : Family V,EdgeCover G E→13*m-1≤E.card) :
    bridgeCount G=6*m-3 := by
  have O : Fintype.card V=24*m-2+2*0 := by omega
  have L : (∃ E : Family V,EdgeCover G E ∧ E.card=13*m-1+0) ∧
       ∀ E : Family V,EdgeCover G E→13*m-1+0≤E.card := low
  obtain ⟨S,hs⟩ := (cubic_near_characterized G hG conn tri hm (r:=0) (by decide) O).mp L
  have cuts : S.ncard=2*m-1 := le_antisymm (by simpa using hs.cutSize.2) hs.cutSize.1
  have bud := cubic_near_budget G hm hs O
  have absent (i : ℕ) (lack : pieceCount G S i=0) (c : CC G S) : (region G S c).card≠i := by
    intro e
    unfold pieceCount at lack
    rw [Set.ncard_eq_zero (Set.toFinite _)] at lack
    exact (Set.eq_empty_iff_forall_notMem.mp lack c) e
  have main (c : CC G S) : ((region G S c).card=1) ∨
      ((region G S c).card=7 ∧ crossing G (region G S c)=1) := by
    rcases hs.pieces c with ⟨z|z,_⟩|⟨z|z|z,h⟩
    · exact Or.inl z
    · exact (absent 5 (by omega) c z).elim
    · exact Or.inr ⟨z,h⟩
    · exact (absent 9 (by omega) c z).elim
    · exact (absent 11 (by omega) c z).elim
  have profile (c : CC G S) : NoBridges (G.induce ((region G S c) : Set V)) := by
    rcases main c with sz|⟨sz,_⟩
    · exact singleton_region_has_no_bridges G _ sz
    · obtain ⟨f⟩ := cubic_seven_pieces G hG tri hs c sz
      exact no_bridge_iso f (fun _ _=>Bypassp07.none)
  have e := bridge_count_tree_cut G hG S hs.independent
    (fun c=>(main c).imp id And.right) (hs.smallTree cuts)
    (fun _ _ na nb ab=>internal_edge_is_not_bridge G S profile na nb ab)
  rw [cuts] at e
  omega

#print axioms planar_first_extremal_bridges
#print axioms cubic_first_extremal_bridges
end CubicExtremalCut
