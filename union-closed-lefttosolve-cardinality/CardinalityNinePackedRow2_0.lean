import CardinalityNinePackedKey
import CardinalityNinePackedBase2_0
import CardinalityNinePackedBase2_1
import CardinalityNinePackedBase2_2
import CardinalityNinePackedBase2_3
import CardinalityNinePackedBase2_4
import CardinalityNinePackedBase2_5
import CardinalityNinePackedBase2_6

namespace UnionClosedBoundary.NineMask

private def packedRow2_0_0_1_1 : PackedRow 2 :=
  ⟨⟨[0, 0],1,1⟩,packedBase2_0,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_0_2_0 : PackedRow 2 :=
  ⟨⟨[0, 0],2,0⟩,packedBase2_1,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_0_2_1 : PackedRow 2 :=
  ⟨⟨[0, 0],2,1⟩,packedBase2_2,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_0_3_0 : PackedRow 2 :=
  ⟨⟨[0, 0],3,0⟩,packedBase2_3,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_0_3_1 : PackedRow 2 :=
  ⟨⟨[0, 0],3,1⟩,packedBase2_4,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_1_0_1 : PackedRow 2 :=
  ⟨⟨[0, 1],0,1⟩,packedBase2_5,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_1_1_0 : PackedRow 2 :=
  ⟨⟨[0, 1],1,0⟩,packedBase2_6,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_1_1_1 : PackedRow 2 :=
  ⟨⟨[0, 1],1,1⟩,packedBase2_7,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_1_2_0 : PackedRow 2 :=
  ⟨⟨[0, 1],2,0⟩,packedBase2_8,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_1_2_1 : PackedRow 2 :=
  ⟨⟨[0, 1],2,1⟩,packedBase2_9,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_1_3_0 : PackedRow 2 :=
  ⟨⟨[0, 1],3,0⟩,packedBase2_10,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_1_3_1 : PackedRow 2 :=
  ⟨⟨[0, 1],3,1⟩,packedBase2_11,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_2_0_0 : PackedRow 2 :=
  ⟨⟨[0, 2],0,0⟩,packedBase2_12,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_2_0_1 : PackedRow 2 :=
  ⟨⟨[0, 2],0,1⟩,packedBase2_13,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_2_1_0 : PackedRow 2 :=
  ⟨⟨[0, 2],1,0⟩,packedBase2_14,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_2_1_1 : PackedRow 2 :=
  ⟨⟨[0, 2],1,1⟩,packedBase2_15,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_2_2_0 : PackedRow 2 :=
  ⟨⟨[0, 2],2,0⟩,packedBase2_16,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_2_2_1 : PackedRow 2 :=
  ⟨⟨[0, 2],2,1⟩,packedBase2_17,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_3_0_0 : PackedRow 2 :=
  ⟨⟨[0, 3],0,0⟩,packedBase2_18,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_3_0_1 : PackedRow 2 :=
  ⟨⟨[0, 3],0,1⟩,packedBase2_19,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_3_1_0 : PackedRow 2 :=
  ⟨⟨[0, 3],1,0⟩,packedBase2_20,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_3_1_1 : PackedRow 2 :=
  ⟨⟨[0, 3],1,1⟩,packedBase2_21,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_3_2_0 : PackedRow 2 :=
  ⟨⟨[0, 3],2,0⟩,packedBase2_22,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_4_0_0 : PackedRow 2 :=
  ⟨⟨[0, 4],0,0⟩,packedBase2_23,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_4_0_1 : PackedRow 2 :=
  ⟨⟨[0, 4],0,1⟩,packedBase2_24,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_4_1_0 : PackedRow 2 :=
  ⟨⟨[0, 4],1,0⟩,packedBase2_25,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow2_0_5_0_0 : PackedRow 2 :=
  ⟨⟨[0, 5],0,0⟩,packedBase2_26,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩

def packedRows2_0 : List (PackedRow 2) := [
  packedRow2_0_0_1_1,
  packedRow2_0_0_2_0,
  packedRow2_0_0_2_1,
  packedRow2_0_0_3_0,
  packedRow2_0_0_3_1,
  packedRow2_0_1_0_1,
  packedRow2_0_1_1_0,
  packedRow2_0_1_1_1,
  packedRow2_0_1_2_0,
  packedRow2_0_1_2_1,
  packedRow2_0_1_3_0,
  packedRow2_0_1_3_1,
  packedRow2_0_2_0_0,
  packedRow2_0_2_0_1,
  packedRow2_0_2_1_0,
  packedRow2_0_2_1_1,
  packedRow2_0_2_2_0,
  packedRow2_0_2_2_1,
  packedRow2_0_3_0_0,
  packedRow2_0_3_0_1,
  packedRow2_0_3_1_0,
  packedRow2_0_3_1_1,
  packedRow2_0_3_2_0,
  packedRow2_0_4_0_0,
  packedRow2_0_4_0_1,
  packedRow2_0_4_1_0,
  packedRow2_0_5_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover2_0 : ∀ P ∈ packedKeysAt 2 0, P ∈ packedRows2_0.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
