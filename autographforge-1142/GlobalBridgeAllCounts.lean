import GlobalBridgeSharp
import CubicMinimumOrder
import ZeroBridgeCube
import ZeroBridgeBipartite

/-! Unified statements for all counts, including zero. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 6000000

def planarOrder : ℕ→ℕ
  | 0 => 8
  | k+1 => 18+5*k+k%2

def unrestrictedOrder : ℕ→ℕ
  | 0 => 6
  | k+1 => 14+4*k+2*(k%2)

theorem planarOrder_lower {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (cub : ∀ x,G.degree x=3) (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G) {b : ℕ} (c : ExactCount V G b) :
    planarOrder b≤Fintype.card V := by
  cases b with
  | zero =>
    let _ : Nonempty V := conn.nonempty
    exact cubic_triangle_free_planar_min_order G cub tri plane
  | succ k =>
    exact global_planar_min G cub tri plane c.count (fun e h=>(c.exactly e).mpr h)

theorem unrestrictedOrder_lower {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (cub : ∀ x,G.degree x=3) (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {b : ℕ} (c : ExactCount V G b) : unrestrictedOrder b≤Fintype.card V := by
  cases b with
  | zero =>
    let _ : Nonempty V := conn.nonempty
    exact cubic_triangle_free_min_order G cub tri
  | succ k =>
    exact global_unrestricted_min G cub tri c.count (fun e h=>(c.exactly e).mpr h)

structure FullWitness (n b : ℕ) where
  V : Type
  finite : Fintype V
  eqDec : DecidableEq V
  graph : SimpleGraph V
  adjDec : DecidableRel graph.Adj
  order : let _ := finite; Fintype.card V=n
  connected : graph.Connected
  cubic : let _ := finite; let _ := adjDec; ∀ x,graph.degree x=3
  triangleFree : ∀ a b c,graph.Adj a b → graph.Adj a c → ¬graph.Adj b c
  bridges : ExactCount V graph b

attribute [instance] FullWitness.finite FullWitness.eqDec FullWitness.adjDec

theorem planarOrder_attained (b : ℕ) :
    ∃ W : FullWitness (planarOrder b) b,PlanarTheorem.HasIndependentEdgeDrawing W.graph := by
  cases b with
  | zero =>
    refine ⟨⟨ZeroBridge.Cube.Z,inferInstance,inferInstance,ZeroBridge.Cube.ambient,inferInstance,
      Fintype.card_fin _,ZeroBridge.Cube.ambient_connected,ZeroBridge.Cube.ambient_cubic,
      ZeroBridge.Cube.ambient_tri,⟨∅,card_empty,?_⟩⟩,ZeroBridge.Cube.ambient_planar⟩
    intro e
    exact ⟨fun h=>(ZeroBridge.Cube.bridge_free e h).elim,fun h=>(notMem_empty e h).elim⟩
  | succ k =>
    obtain ⟨R,n,p,⟨c⟩⟩ := global_planar_attains k
    exact ⟨⟨R.V,R.finite,R.eqDec,R.graph,R.adjDec,n,R.connected,R.cubic,R.tri,c⟩,p⟩

theorem unrestrictedOrder_attained (b : ℕ) : Nonempty (FullWitness (unrestrictedOrder b) b) := by
  cases b with
  | zero =>
    refine ⟨⟨ZeroBridge.Bipartite.Z,inferInstance,inferInstance,ZeroBridge.Bipartite.ambient,inferInstance,
      Fintype.card_fin _,ZeroBridge.Bipartite.ambient_connected,ZeroBridge.Bipartite.ambient_cubic,
      ZeroBridge.Bipartite.ambient_tri,⟨∅,card_empty,?_⟩⟩⟩
    intro e
    exact ⟨fun h=>(ZeroBridge.Bipartite.bridge_free e h).elim,fun h=>(notMem_empty e h).elim⟩
  | succ k =>
    obtain ⟨R,n,⟨c⟩⟩ := global_unrestricted_attains k
    exact ⟨⟨R.V,R.finite,R.eqDec,R.graph,R.adjDec,n,R.connected,R.cubic,R.tri,c⟩⟩

#print axioms planarOrder_lower
#print axioms unrestrictedOrder_lower
#print axioms planarOrder_attained
#print axioms unrestrictedOrder_attained
end CubicAttachment.BridgeWeight
