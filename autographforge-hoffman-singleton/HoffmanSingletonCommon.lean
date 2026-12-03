import HoffmanSingletonRow00
import HoffmanSingletonRow01
import HoffmanSingletonRow02
import HoffmanSingletonRow03
import HoffmanSingletonRow04
import HoffmanSingletonRow05
import HoffmanSingletonRow06
import HoffmanSingletonRow07
import HoffmanSingletonRow08
import HoffmanSingletonRow09
import HoffmanSingletonRow10
import HoffmanSingletonRow11
import HoffmanSingletonRow12
import HoffmanSingletonRow13
import HoffmanSingletonRow14
import HoffmanSingletonRow15
import HoffmanSingletonRow16
import HoffmanSingletonRow17
import HoffmanSingletonRow18
import HoffmanSingletonRow19
import HoffmanSingletonRow20
import HoffmanSingletonRow21
import HoffmanSingletonRow22
import HoffmanSingletonRow23
import HoffmanSingletonRow24
import HoffmanSingletonRow25
import HoffmanSingletonRow26
import HoffmanSingletonRow27
import HoffmanSingletonRow28
import HoffmanSingletonRow29
import HoffmanSingletonRow30
import HoffmanSingletonRow31
import HoffmanSingletonRow32
import HoffmanSingletonRow33
import HoffmanSingletonRow34
import HoffmanSingletonRow35
import HoffmanSingletonRow36
import HoffmanSingletonRow37
import HoffmanSingletonRow38
import HoffmanSingletonRow39
import HoffmanSingletonRow40
import HoffmanSingletonRow41
import HoffmanSingletonRow42
import HoffmanSingletonRow43
import HoffmanSingletonRow44
import HoffmanSingletonRow45
import HoffmanSingletonRow46
import HoffmanSingletonRow47
import HoffmanSingletonRow48
import HoffmanSingletonRow49

namespace HoffmanSingleton
set_option maxHeartbeats 1000000

private theorem packed_group_0 (i : Fin 5) (v : Vertex) :
    fastEdge (index 0 i) v=edge (index 0 i) v ∧
      fastCommon (index 0 i) v=fastExpected (index 0 i) v := by
  fin_cases i
  · exact ⟨edge_00 v,packedOkay_sound (packed_00 v)⟩
  · exact ⟨edge_01 v,packedOkay_sound (packed_01 v)⟩
  · exact ⟨edge_02 v,packedOkay_sound (packed_02 v)⟩
  · exact ⟨edge_03 v,packedOkay_sound (packed_03 v)⟩
  · exact ⟨edge_04 v,packedOkay_sound (packed_04 v)⟩

private theorem packed_group_1 (i : Fin 5) (v : Vertex) :
    fastEdge (index 1 i) v=edge (index 1 i) v ∧
      fastCommon (index 1 i) v=fastExpected (index 1 i) v := by
  fin_cases i
  · exact ⟨edge_05 v,packedOkay_sound (packed_05 v)⟩
  · exact ⟨edge_06 v,packedOkay_sound (packed_06 v)⟩
  · exact ⟨edge_07 v,packedOkay_sound (packed_07 v)⟩
  · exact ⟨edge_08 v,packedOkay_sound (packed_08 v)⟩
  · exact ⟨edge_09 v,packedOkay_sound (packed_09 v)⟩

private theorem packed_group_2 (i : Fin 5) (v : Vertex) :
    fastEdge (index 2 i) v=edge (index 2 i) v ∧
      fastCommon (index 2 i) v=fastExpected (index 2 i) v := by
  fin_cases i
  · exact ⟨edge_10 v,packedOkay_sound (packed_10 v)⟩
  · exact ⟨edge_11 v,packedOkay_sound (packed_11 v)⟩
  · exact ⟨edge_12 v,packedOkay_sound (packed_12 v)⟩
  · exact ⟨edge_13 v,packedOkay_sound (packed_13 v)⟩
  · exact ⟨edge_14 v,packedOkay_sound (packed_14 v)⟩

private theorem packed_group_3 (i : Fin 5) (v : Vertex) :
    fastEdge (index 3 i) v=edge (index 3 i) v ∧
      fastCommon (index 3 i) v=fastExpected (index 3 i) v := by
  fin_cases i
  · exact ⟨edge_15 v,packedOkay_sound (packed_15 v)⟩
  · exact ⟨edge_16 v,packedOkay_sound (packed_16 v)⟩
  · exact ⟨edge_17 v,packedOkay_sound (packed_17 v)⟩
  · exact ⟨edge_18 v,packedOkay_sound (packed_18 v)⟩
  · exact ⟨edge_19 v,packedOkay_sound (packed_19 v)⟩

private theorem packed_group_4 (i : Fin 5) (v : Vertex) :
    fastEdge (index 4 i) v=edge (index 4 i) v ∧
      fastCommon (index 4 i) v=fastExpected (index 4 i) v := by
  fin_cases i
  · exact ⟨edge_20 v,packedOkay_sound (packed_20 v)⟩
  · exact ⟨edge_21 v,packedOkay_sound (packed_21 v)⟩
  · exact ⟨edge_22 v,packedOkay_sound (packed_22 v)⟩
  · exact ⟨edge_23 v,packedOkay_sound (packed_23 v)⟩
  · exact ⟨edge_24 v,packedOkay_sound (packed_24 v)⟩

private theorem packed_group_5 (i : Fin 5) (v : Vertex) :
    fastEdge (index 5 i) v=edge (index 5 i) v ∧
      fastCommon (index 5 i) v=fastExpected (index 5 i) v := by
  fin_cases i
  · exact ⟨edge_25 v,packedOkay_sound (packed_25 v)⟩
  · exact ⟨edge_26 v,packedOkay_sound (packed_26 v)⟩
  · exact ⟨edge_27 v,packedOkay_sound (packed_27 v)⟩
  · exact ⟨edge_28 v,packedOkay_sound (packed_28 v)⟩
  · exact ⟨edge_29 v,packedOkay_sound (packed_29 v)⟩

private theorem packed_group_6 (i : Fin 5) (v : Vertex) :
    fastEdge (index 6 i) v=edge (index 6 i) v ∧
      fastCommon (index 6 i) v=fastExpected (index 6 i) v := by
  fin_cases i
  · exact ⟨edge_30 v,packedOkay_sound (packed_30 v)⟩
  · exact ⟨edge_31 v,packedOkay_sound (packed_31 v)⟩
  · exact ⟨edge_32 v,packedOkay_sound (packed_32 v)⟩
  · exact ⟨edge_33 v,packedOkay_sound (packed_33 v)⟩
  · exact ⟨edge_34 v,packedOkay_sound (packed_34 v)⟩

private theorem packed_group_7 (i : Fin 5) (v : Vertex) :
    fastEdge (index 7 i) v=edge (index 7 i) v ∧
      fastCommon (index 7 i) v=fastExpected (index 7 i) v := by
  fin_cases i
  · exact ⟨edge_35 v,packedOkay_sound (packed_35 v)⟩
  · exact ⟨edge_36 v,packedOkay_sound (packed_36 v)⟩
  · exact ⟨edge_37 v,packedOkay_sound (packed_37 v)⟩
  · exact ⟨edge_38 v,packedOkay_sound (packed_38 v)⟩
  · exact ⟨edge_39 v,packedOkay_sound (packed_39 v)⟩

private theorem packed_group_8 (i : Fin 5) (v : Vertex) :
    fastEdge (index 8 i) v=edge (index 8 i) v ∧
      fastCommon (index 8 i) v=fastExpected (index 8 i) v := by
  fin_cases i
  · exact ⟨edge_40 v,packedOkay_sound (packed_40 v)⟩
  · exact ⟨edge_41 v,packedOkay_sound (packed_41 v)⟩
  · exact ⟨edge_42 v,packedOkay_sound (packed_42 v)⟩
  · exact ⟨edge_43 v,packedOkay_sound (packed_43 v)⟩
  · exact ⟨edge_44 v,packedOkay_sound (packed_44 v)⟩

private theorem packed_group_9 (i : Fin 5) (v : Vertex) :
    fastEdge (index 9 i) v=edge (index 9 i) v ∧
      fastCommon (index 9 i) v=fastExpected (index 9 i) v := by
  fin_cases i
  · exact ⟨edge_45 v,packedOkay_sound (packed_45 v)⟩
  · exact ⟨edge_46 v,packedOkay_sound (packed_46 v)⟩
  · exact ⟨edge_47 v,packedOkay_sound (packed_47 v)⟩
  · exact ⟨edge_48 v,packedOkay_sound (packed_48 v)⟩
  · exact ⟨edge_49 v,packedOkay_sound (packed_49 v)⟩

theorem packed_checks (u v : Vertex) :
    fastEdge u v=edge u v ∧ fastCommon u v=fastExpected u v := by
  refine all_blocks (fun u=>∀ v : Vertex,fastEdge u v=edge u v ∧ fastCommon u v=fastExpected u v) ?_ u v
  intro k i v
  fin_cases k
  · exact packed_group_0 i v
  · exact packed_group_1 i v
  · exact packed_group_2 i v
  · exact packed_group_3 i v
  · exact packed_group_4 i v
  · exact packed_group_5 i v
  · exact packed_group_6 i v
  · exact packed_group_7 i v
  · exact packed_group_8 i v
  · exact packed_group_9 i v

theorem common_exact (u v : Vertex) : common u v=expected u v := by
  have hc : fastCommon u v=common u v := by
    unfold fastCommon common
    congr 1
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.testBit_and]
    change (fastEdge u w && fastEdge v w)=true ↔ (edge u w && edge v w)=true
    rw [(packed_checks u w).1,(packed_checks v w).1]
  have he : fastExpected u v=expected u v := by
    simp only [fastExpected,expected,(packed_checks u v).1]
  rw [←hc,←he]
  exact (packed_checks u v).2

#print axioms common_exact
end HoffmanSingleton
