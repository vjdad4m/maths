import CardinalityNinePackedKey
import CardinalityNinePackedBase2_10
import CardinalityNinePackedBase2_5
import CardinalityNinePackedBase2_6

namespace UnionClosedBoundary.NineMask

private def packedRow2_4_0_0_0 : PackedRow 2 :=
  ⟨⟨[4, 0],0,0⟩,packedBase2_23,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_4_0_0_1 : PackedRow 2 :=
  ⟨⟨[4, 0],0,1⟩,packedBase2_24,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_4_0_1_0 : PackedRow 2 :=
  ⟨⟨[4, 0],1,0⟩,packedBase2_25,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_4_1_0_0 : PackedRow 2 :=
  ⟨⟨[4, 1],0,0⟩,packedBase2_41,[1, 0, 3, 4, 5, 6, 2, 7, 8],by decide +kernel⟩

def packedRows2_4 : List (PackedRow 2) := [
  packedRow2_4_0_0_0,
  packedRow2_4_0_0_1,
  packedRow2_4_0_1_0,
  packedRow2_4_1_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover2_4 : ∀ P ∈ packedKeysAt 2 4, P ∈ packedRows2_4.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
