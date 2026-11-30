import CardinalityNinePackedKey
import CardinalityNinePackedBase2_6

namespace UnionClosedBoundary.NineMask

private def packedRow2_5_0_0_0 : PackedRow 2 :=
  ⟨⟨[5, 0],0,0⟩,packedBase2_26,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩

def packedRows2_5 : List (PackedRow 2) := [
  packedRow2_5_0_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover2_5 : ∀ P ∈ packedKeysAt 2 5, P ∈ packedRows2_5.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
