import CardinalityNinePackedKey
import CardinalityNinePackedBase2_10
import CardinalityNinePackedBase2_11
import CardinalityNinePackedBase2_3
import CardinalityNinePackedBase2_4
import CardinalityNinePackedBase2_8
import CardinalityNinePackedBase2_9

namespace UnionClosedBoundary.NineMask

private def packedRow2_2_0_0_0 : PackedRow 2 :=
  ⟨⟨[2, 0],0,0⟩,packedBase2_12,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_0_0_1 : PackedRow 2 :=
  ⟨⟨[2, 0],0,1⟩,packedBase2_13,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_0_1_0 : PackedRow 2 :=
  ⟨⟨[2, 0],1,0⟩,packedBase2_14,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_0_1_1 : PackedRow 2 :=
  ⟨⟨[2, 0],1,1⟩,packedBase2_15,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_0_2_0 : PackedRow 2 :=
  ⟨⟨[2, 0],2,0⟩,packedBase2_16,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_0_2_1 : PackedRow 2 :=
  ⟨⟨[2, 0],2,1⟩,packedBase2_17,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_1_0_0 : PackedRow 2 :=
  ⟨⟨[2, 1],0,0⟩,packedBase2_33,[1, 0, 3, 4, 2, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_1_0_1 : PackedRow 2 :=
  ⟨⟨[2, 1],0,1⟩,packedBase2_34,[1, 0, 3, 4, 2, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_1_1_0 : PackedRow 2 :=
  ⟨⟨[2, 1],1,0⟩,packedBase2_35,[1, 0, 3, 4, 2, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_1_1_1 : PackedRow 2 :=
  ⟨⟨[2, 1],1,1⟩,packedBase2_36,[1, 0, 3, 4, 2, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_1_2_0 : PackedRow 2 :=
  ⟨⟨[2, 1],2,0⟩,packedBase2_37,[1, 0, 3, 4, 2, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_2_0_0 : PackedRow 2 :=
  ⟨⟨[2, 2],0,0⟩,packedBase2_42,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_2_0_1 : PackedRow 2 :=
  ⟨⟨[2, 2],0,1⟩,packedBase2_43,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_2_1_0 : PackedRow 2 :=
  ⟨⟨[2, 2],1,0⟩,packedBase2_44,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_2_3_0_0 : PackedRow 2 :=
  ⟨⟨[2, 3],0,0⟩,packedBase2_45,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩

def packedRows2_2 : List (PackedRow 2) := [
  packedRow2_2_0_0_0,
  packedRow2_2_0_0_1,
  packedRow2_2_0_1_0,
  packedRow2_2_0_1_1,
  packedRow2_2_0_2_0,
  packedRow2_2_0_2_1,
  packedRow2_2_1_0_0,
  packedRow2_2_1_0_1,
  packedRow2_2_1_1_0,
  packedRow2_2_1_1_1,
  packedRow2_2_1_2_0,
  packedRow2_2_2_0_0,
  packedRow2_2_2_0_1,
  packedRow2_2_2_1_0,
  packedRow2_2_3_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover2_2 : ∀ P ∈ packedKeysAt 2 2, P ∈ packedRows2_2.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
