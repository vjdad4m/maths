import CardinalityNinePackedKey
import CardinalityNinePackedBase4_1

namespace UnionClosedBoundary.NineMask

private def packedRow4_2_0_0_0_0_0 : PackedRow 4 :=
  ⟨⟨[2, 0, 0, 0],0,0⟩,packedBase4_7,[3, 0, 1, 2, 4, 5, 6, 7, 8],by decide +kernel⟩

def packedRows4_2 : List (PackedRow 4) := [
  packedRow4_2_0_0_0_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover4_2 : ∀ P ∈ packedKeysAt 4 2, P ∈ packedRows4_2.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
