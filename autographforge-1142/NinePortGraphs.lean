import PortablePrisms
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace CubicAttachment.NinePort
open Finset SimpleGraph
abbrev V := Fin 9
private def masks : Fin 4 → V → ℕ := ![![268,276,35,193,194,196,56,56,3],![268,304,81,97,134,138,140,112,3],![268,304,81,161,134,74,164,88,3],![268,304,81,193,134,194,44,56,3]]
def bit (c : Fin 4) (a b : V) : Bool := (masks c a).testBit b.val
private theorem sym : ∀ c a b,bit c a b=bit c b a := by decide
private theorem loop : ∀ c a,bit c a a=false := by decide
def model (c : Fin 4) : SimpleGraph V where
  Adj a b := bit c a b=true
  symm := ⟨fun a b h=>by rw [sym]; exact h⟩
  loopless := ⟨fun a h=>by rw [loop] at h; contradiction⟩

instance (c : Fin 4) : DecidableRel (model c).Adj := fun a b=>inferInstanceAs (Decidable (bit c a b=true))

def cubeMap : V→V := ![0,1,3,4,2,5,7,6,8]
private theorem cubeInj : Function.Injective cubeMap := by decide
private theorem cubeAdj : ∀ a b : V,bit 1 a b=Prisms.p1.bit (cubeMap a) (cubeMap b) := by decide

noncomputable def cubeIso : model 1 ≃g Prisms.p1.G where
  toEquiv := Equiv.ofBijective cubeMap ⟨cubeInj,Finite.injective_iff_surjective.mp cubeInj⟩
  map_rel_iff' := by intro a b; change (Prisms.p1.bit (cubeMap a) (cubeMap b)=true) ↔ (bit 1 a b=true); rw [cubeAdj]

#print axioms cubeIso
end CubicAttachment.NinePort
