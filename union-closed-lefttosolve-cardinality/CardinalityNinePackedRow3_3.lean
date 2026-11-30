import CardinalityNinePackedKey
import CardinalityNinePackedBase3_12
import CardinalityNinePackedBase3_8

namespace UnionClosedBoundary.NineMask

private def packedRow3_3_0_0_0_0 : PackedRow 3 :=
  ⟨⟨[3, 0, 0],0,0⟩,packedBase3_32,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_3_0_0_0_1 : PackedRow 3 :=
  ⟨⟨[3, 0, 0],0,1⟩,packedBase3_34,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_3_0_0_0_2 : PackedRow 3 :=
  ⟨⟨[3, 0, 0],0,2⟩,packedBase3_34,[2, 1, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_3_0_0_0_8 : PackedRow 3 :=
  ⟨⟨[3, 0, 0],0,8⟩,packedBase3_33,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_3_0_0_1_0 : PackedRow 3 :=
  ⟨⟨[3, 0, 0],1,0⟩,packedBase3_35,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_3_0_1_0_0 : PackedRow 3 :=
  ⟨⟨[3, 0, 1],0,0⟩,packedBase3_51,[2, 0, 1, 4, 5, 6, 3, 7, 8],by decide +kernel⟩
private def packedRow3_3_1_0_0_0 : PackedRow 3 :=
  ⟨⟨[3, 1, 0],0,0⟩,packedBase3_51,[2, 1, 0, 4, 5, 6, 3, 7, 8],by decide +kernel⟩

def packedRows3_3 : List (PackedRow 3) := [
  packedRow3_3_0_0_0_0,
  packedRow3_3_0_0_0_1,
  packedRow3_3_0_0_0_2,
  packedRow3_3_0_0_0_8,
  packedRow3_3_0_0_1_0,
  packedRow3_3_0_1_0_0,
  packedRow3_3_1_0_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover3_3 : ∀ P ∈ packedKeysAt 3 3, P ∈ packedRows3_3.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
