import CardinalityNinePackedKey
import CardinalityNinePackedBase3_9

namespace UnionClosedBoundary.NineMask

private def packedRow3_4_0_0_0_0 : PackedRow 3 :=
  ⟨⟨[4, 0, 0],0,0⟩,packedBase3_36,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩

def packedRows3_4 : List (PackedRow 3) := [
  packedRow3_4_0_0_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover3_4 : ∀ P ∈ packedKeysAt 3 4, P ∈ packedRows3_4.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
