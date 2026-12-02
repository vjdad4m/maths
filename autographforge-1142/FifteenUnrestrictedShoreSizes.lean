import BridgeShoreSplit
import ShortLeafBridges

namespace CubicAttachment.BridgeShore
open Finset SimpleGraph CubicLocalCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem fifteen_unrestricted_shore_sizes (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (size : A.card=15) (S : Split G A) :
    (S.B.card=7 ∧ (A\S.B).card=8) ∨ (S.B.card=9 ∧ (A\S.B).card=6) := by
  have P := crossing_parity G cub S.B
  rw [S.oneExit] at P
  have odd : Odd S.B.card := ⟨S.B.card/2, by omega⟩
  have seven := seven_of_single_crossing G cub tri odd S.oneExit
  have six := CubicExtremalCut.two_exits_needs_six G cub tri
    (show (A\S.B).Nonempty from ⟨S.b,S.bRest⟩) S.twoExits
  have e := card_sdiff_add_card_eq_card S.subset
  rw [size] at e
  rcases odd with ⟨k,hk⟩
  omega

#print axioms fifteen_unrestricted_shore_sizes
end CubicAttachment.BridgeShore
