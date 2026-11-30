import CardinalityNinePackedKey
import CardinalityNinePackedBase2_10
import CardinalityNinePackedBase2_11
import CardinalityNinePackedBase2_4
import CardinalityNinePackedBase2_5
import CardinalityNinePackedBase2_9

namespace UnionClosedBoundary.NineMask

private def packedRow2_3_0_0_0 : PackedRow 2 :=
  ⟨⟨[3, 0],0,0⟩,packedBase2_18,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_3_0_0_1 : PackedRow 2 :=
  ⟨⟨[3, 0],0,1⟩,packedBase2_19,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_3_0_1_0 : PackedRow 2 :=
  ⟨⟨[3, 0],1,0⟩,packedBase2_20,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_3_0_1_1 : PackedRow 2 :=
  ⟨⟨[3, 0],1,1⟩,packedBase2_21,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_3_0_2_0 : PackedRow 2 :=
  ⟨⟨[3, 0],2,0⟩,packedBase2_22,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_3_1_0_0 : PackedRow 2 :=
  ⟨⟨[3, 1],0,0⟩,packedBase2_38,[1, 0, 3, 4, 5, 2, 6, 7, 8],by decide +kernel⟩
private def packedRow2_3_1_0_1 : PackedRow 2 :=
  ⟨⟨[3, 1],0,1⟩,packedBase2_39,[1, 0, 3, 4, 5, 2, 6, 7, 8],by decide +kernel⟩
private def packedRow2_3_1_1_0 : PackedRow 2 :=
  ⟨⟨[3, 1],1,0⟩,packedBase2_40,[1, 0, 3, 4, 5, 2, 6, 7, 8],by decide +kernel⟩
private def packedRow2_3_2_0_0 : PackedRow 2 :=
  ⟨⟨[3, 2],0,0⟩,packedBase2_45,[1, 0, 4, 5, 6, 2, 3, 7, 8],by decide +kernel⟩

def packedRows2_3 : List (PackedRow 2) := [
  packedRow2_3_0_0_0,
  packedRow2_3_0_0_1,
  packedRow2_3_0_1_0,
  packedRow2_3_0_1_1,
  packedRow2_3_0_2_0,
  packedRow2_3_1_0_0,
  packedRow2_3_1_0_1,
  packedRow2_3_1_1_0,
  packedRow2_3_2_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover2_3 : ∀ P ∈ packedKeysAt 2 3, P ∈ packedRows2_3.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
