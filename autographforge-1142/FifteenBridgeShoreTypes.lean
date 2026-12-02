import BridgeShoreSplit
import ShortLeafBridges
import NinePortComplete
import SixTwoExitRegion

/-! The two shores of an internal bridge in an extremal 15-vertex planar
one-exit piece have orders 9 and 6 and are determined separately. -/
namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option maxHeartbeats 6000000

theorem fifteen_shore_sizes (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (size : A.card=15) (S : Split G A) :
    S.B.card=9 ∧ (A\S.B).card=6 := by
  have P := crossing_parity G cub S.B
  rw [S.oneExit] at P
  have odd : Odd S.B.card := ⟨S.B.card/2,by omega⟩
  have low := seven_of_single_crossing G cub tri odd S.oneExit
  have noSeven : S.B.card≠7 := by
    intro h
    obtain ⟨f⟩ := PlanarCutBound.seven_cut_subdivision G cub tri h S.oneExit
    exact (PlanarTheorem.geometric_exclusion plane).false f
  have six := CubicExtremalCut.two_exits_needs_six G cub tri
    (show (A\S.B).Nonempty from ⟨S.b,S.bRest⟩) S.twoExits
  have e := card_sdiff_add_card_eq_card S.subset
  rw [size] at e
  rcases odd with ⟨k,hk⟩
  omega

theorem fifteen_shore_types (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (size : A.card=15) (S : Split G A) :
    Nonempty (G.induce (S.B : Set V) ≃g Prisms.p1.G) ∧
    Nonempty (G.induce ((A\S.B : Finset V) : Set V) ≃g SixTwoExit.model 62) := by
  obtain ⟨bSize,cSize⟩ := fifteen_shore_sizes G cub tri plane size S
  constructor
  · exact NinePort.nine_planar_cube
      (G.induce (S.B : Set V))
      ((Fintype.card_coe S.B).trans bSize)
      (one_edge_degree_profile G cub S.oneExit)
      (fun a b c=>tri a.val b.val c.val)
      (NinePort.drawing_of_embedding plane
        (SimpleGraph.Embedding.induce (S.B : Set V)))
  · exact SixTwoExit.six_with_two_exits_is_k33_minus_edge G cub tri cSize S.twoExits

#print axioms fifteen_shore_sizes
#print axioms fifteen_shore_types
end CubicAttachment.BridgeShore
