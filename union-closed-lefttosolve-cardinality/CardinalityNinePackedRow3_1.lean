import CardinalityNinePackedKey
import CardinalityNinePackedBase3_10
import CardinalityNinePackedBase3_11
import CardinalityNinePackedBase3_12
import CardinalityNinePackedBase3_13
import CardinalityNinePackedBase3_14
import CardinalityNinePackedBase3_2
import CardinalityNinePackedBase3_3
import CardinalityNinePackedBase3_4
import CardinalityNinePackedBase3_5
import CardinalityNinePackedBase3_9

namespace UnionClosedBoundary.NineMask

private def packedRow3_1_0_0_0_1 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],0,1⟩,packedBase3_11,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_0_2 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],0,2⟩,packedBase3_11,[2, 1, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_0_3 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],0,3⟩,packedBase3_13,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_0_8 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],0,8⟩,packedBase3_10,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_0_9 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],0,9⟩,packedBase3_12,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_0_10 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],0,10⟩,packedBase3_12,[2, 1, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_0_11 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],0,11⟩,packedBase3_14,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_1_0 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],1,0⟩,packedBase3_15,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_1_1 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],1,1⟩,packedBase3_17,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_1_2 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],1,2⟩,packedBase3_17,[2, 1, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_1_3 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],1,3⟩,packedBase3_19,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_1_8 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],1,8⟩,packedBase3_16,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_1_9 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],1,9⟩,packedBase3_18,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_1_10 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],1,10⟩,packedBase3_18,[2, 1, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_2_0 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],2,0⟩,packedBase3_20,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_2_1 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],2,1⟩,packedBase3_22,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_2_2 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],2,2⟩,packedBase3_22,[2, 1, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_0_2_8 : PackedRow 3 :=
  ⟨⟨[1, 0, 0],2,8⟩,packedBase3_21,[2, 0, 1, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_0_0 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],0,0⟩,packedBase3_37,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_0_1 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],0,1⟩,packedBase3_38,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_0_2 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],0,2⟩,packedBase3_40,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_0_3 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],0,3⟩,packedBase3_41,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_0_8 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],0,8⟩,packedBase3_38,[2, 0, 1, 4, 3, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_0_9 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],0,9⟩,packedBase3_39,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_0_10 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],0,10⟩,packedBase3_41,[2, 0, 1, 4, 3, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_1_0 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],1,0⟩,packedBase3_42,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_1_1 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],1,1⟩,packedBase3_43,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_1_2 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],1,2⟩,packedBase3_44,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_1_8 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],1,8⟩,packedBase3_43,[2, 0, 1, 4, 3, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_1_2_0 : PackedRow 3 :=
  ⟨⟨[1, 0, 1],2,0⟩,packedBase3_45,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_2_0_0 : PackedRow 3 :=
  ⟨⟨[1, 0, 2],0,0⟩,packedBase3_46,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_2_0_1 : PackedRow 3 :=
  ⟨⟨[1, 0, 2],0,1⟩,packedBase3_47,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_2_0_2 : PackedRow 3 :=
  ⟨⟨[1, 0, 2],0,2⟩,packedBase3_49,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_2_0_8 : PackedRow 3 :=
  ⟨⟨[1, 0, 2],0,8⟩,packedBase3_48,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_2_1_0 : PackedRow 3 :=
  ⟨⟨[1, 0, 2],1,0⟩,packedBase3_50,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_0_3_0_0 : PackedRow 3 :=
  ⟨⟨[1, 0, 3],0,0⟩,packedBase3_51,[1, 0, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_0_0 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],0,0⟩,packedBase3_37,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_0_1 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],0,1⟩,packedBase3_40,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_0_2 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],0,2⟩,packedBase3_38,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_0_3 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],0,3⟩,packedBase3_41,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_0_8 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],0,8⟩,packedBase3_38,[2, 1, 0, 4, 3, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_0_9 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],0,9⟩,packedBase3_41,[2, 1, 0, 4, 3, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_0_10 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],0,10⟩,packedBase3_39,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_1_0 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],1,0⟩,packedBase3_42,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_1_1 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],1,1⟩,packedBase3_44,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_1_2 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],1,2⟩,packedBase3_43,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_1_8 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],1,8⟩,packedBase3_43,[2, 1, 0, 4, 3, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_0_2_0 : PackedRow 3 :=
  ⟨⟨[1, 1, 0],2,0⟩,packedBase3_45,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_1_0_0 : PackedRow 3 :=
  ⟨⟨[1, 1, 1],0,0⟩,packedBase3_53,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_1_0_1 : PackedRow 3 :=
  ⟨⟨[1, 1, 1],0,1⟩,packedBase3_54,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_1_0_2 : PackedRow 3 :=
  ⟨⟨[1, 1, 1],0,2⟩,packedBase3_54,[0, 2, 1, 3, 5, 4, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_1_0_8 : PackedRow 3 :=
  ⟨⟨[1, 1, 1],0,8⟩,packedBase3_54,[2, 0, 1, 5, 3, 4, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_1_1_0 : PackedRow 3 :=
  ⟨⟨[1, 1, 1],1,0⟩,packedBase3_55,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_1_2_0_0 : PackedRow 3 :=
  ⟨⟨[1, 1, 2],0,0⟩,packedBase3_56,[0, 1, 2, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_2_0_0_0 : PackedRow 3 :=
  ⟨⟨[1, 2, 0],0,0⟩,packedBase3_46,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_2_0_0_1 : PackedRow 3 :=
  ⟨⟨[1, 2, 0],0,1⟩,packedBase3_49,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_2_0_0_2 : PackedRow 3 :=
  ⟨⟨[1, 2, 0],0,2⟩,packedBase3_47,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_2_0_0_8 : PackedRow 3 :=
  ⟨⟨[1, 2, 0],0,8⟩,packedBase3_48,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_2_0_1_0 : PackedRow 3 :=
  ⟨⟨[1, 2, 0],1,0⟩,packedBase3_50,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩
private def packedRow3_1_2_1_0_0 : PackedRow 3 :=
  ⟨⟨[1, 2, 1],0,0⟩,packedBase3_56,[0, 2, 1, 3, 5, 6, 4, 7, 8],by decide +kernel⟩
private def packedRow3_1_3_0_0_0 : PackedRow 3 :=
  ⟨⟨[1, 3, 0],0,0⟩,packedBase3_51,[1, 2, 0, 3, 4, 5, 6, 7, 8],by decide +kernel⟩

def packedRows3_1 : List (PackedRow 3) := [
  packedRow3_1_0_0_0_1,
  packedRow3_1_0_0_0_2,
  packedRow3_1_0_0_0_3,
  packedRow3_1_0_0_0_8,
  packedRow3_1_0_0_0_9,
  packedRow3_1_0_0_0_10,
  packedRow3_1_0_0_0_11,
  packedRow3_1_0_0_1_0,
  packedRow3_1_0_0_1_1,
  packedRow3_1_0_0_1_2,
  packedRow3_1_0_0_1_3,
  packedRow3_1_0_0_1_8,
  packedRow3_1_0_0_1_9,
  packedRow3_1_0_0_1_10,
  packedRow3_1_0_0_2_0,
  packedRow3_1_0_0_2_1,
  packedRow3_1_0_0_2_2,
  packedRow3_1_0_0_2_8,
  packedRow3_1_0_1_0_0,
  packedRow3_1_0_1_0_1,
  packedRow3_1_0_1_0_2,
  packedRow3_1_0_1_0_3,
  packedRow3_1_0_1_0_8,
  packedRow3_1_0_1_0_9,
  packedRow3_1_0_1_0_10,
  packedRow3_1_0_1_1_0,
  packedRow3_1_0_1_1_1,
  packedRow3_1_0_1_1_2,
  packedRow3_1_0_1_1_8,
  packedRow3_1_0_1_2_0,
  packedRow3_1_0_2_0_0,
  packedRow3_1_0_2_0_1,
  packedRow3_1_0_2_0_2,
  packedRow3_1_0_2_0_8,
  packedRow3_1_0_2_1_0,
  packedRow3_1_0_3_0_0,
  packedRow3_1_1_0_0_0,
  packedRow3_1_1_0_0_1,
  packedRow3_1_1_0_0_2,
  packedRow3_1_1_0_0_3,
  packedRow3_1_1_0_0_8,
  packedRow3_1_1_0_0_9,
  packedRow3_1_1_0_0_10,
  packedRow3_1_1_0_1_0,
  packedRow3_1_1_0_1_1,
  packedRow3_1_1_0_1_2,
  packedRow3_1_1_0_1_8,
  packedRow3_1_1_0_2_0,
  packedRow3_1_1_1_0_0,
  packedRow3_1_1_1_0_1,
  packedRow3_1_1_1_0_2,
  packedRow3_1_1_1_0_8,
  packedRow3_1_1_1_1_0,
  packedRow3_1_1_2_0_0,
  packedRow3_1_2_0_0_0,
  packedRow3_1_2_0_0_1,
  packedRow3_1_2_0_0_2,
  packedRow3_1_2_0_0_8,
  packedRow3_1_2_0_1_0,
  packedRow3_1_2_1_0_0,
  packedRow3_1_3_0_0_0
]
set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem packedRowsCover3_1 : ∀ P ∈ packedKeysAt 3 1, P ∈ packedRows3_1.map PackedRow.key :=
  by decide +kernel

end UnionClosedBoundary.NineMask
