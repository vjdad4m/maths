import FifteenBridgeShoreTypes
import FifteenBridgeGlue

/-! Exact classification at the first possible order of an internal bridge. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem fifteen_planar_one_exit_internal_bridge_unique
    (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (size : A.card=15) (one : crossing G A=1)
    {u v : (A : Set V)} (uv : (G.induce (A : Set V)).Adj u v)
    (br : (G.induce (A : Set V)).IsBridge s(u,v)) :
    Nonempty (G.induce (A : Set V) ≃g FifteenBridge.G) := by
  obtain ⟨S⟩ := internal_bridge_splits_one_exit G one uv br
  obtain ⟨⟨F⟩,⟨E⟩⟩ := fifteen_shore_types G cub tri plane size S
  obtain ⟨E',eb,_⟩ := rooted_k33minus_iso G S cub E
  exact gluing_from_rooted_shores G S F E' (detached_cube_iso_port G S cub F) eb

#print axioms fifteen_planar_one_exit_internal_bridge_unique
end CubicAttachment.BridgeShore
