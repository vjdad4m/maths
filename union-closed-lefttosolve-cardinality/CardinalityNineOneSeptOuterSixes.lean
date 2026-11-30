import CardinalityNineOmissionShapeEnumeration
import CardinalityNineOuterRepair0
import CardinalityNineOuterRepair1
import CardinalityNineOuterRepair2
import CardinalityNineOuterRepair3
import CardinalityNineOuterRepair4
import CardinalityNineOuterRepair5
import CardinalityNineOuterRepair6
import CardinalityNineOuterRepair7
import CardinalityNineOuterRepair8
import CardinalityNineOuterRepair9
import CardinalityNineOuterRepair10
import CardinalityNineOuterRepair11
import CardinalityNineOuterRepair12
import CardinalityNineOuterRepair13
import CardinalityNineOuterRepair14
import CardinalityNineOuterRepair15
import CardinalityNineOuterRepair16
import CardinalityNineOuterRepair17
import CardinalityNineOuterRepair18
import CardinalityNineOuterRepair19
import CardinalityNineOuterRepair20
import CardinalityNineOuterRepair21
import CardinalityNineOuterRepair22
import CardinalityNineOuterRepair23
import CardinalityNineOuterRepair24
import CardinalityNineOuterRepair25
import CardinalityNineOuterRepair26
import CardinalityNineOuterRepair27
import CardinalityNineOuterRepair28
import CardinalityNineOuterRepair29
import CardinalityNineOuterRepair30
import CardinalityNineOuterRepair31
import CardinalityNineOuterRepair32
import CardinalityNineOuterRepair33
import CardinalityNineOuterRepair34
import CardinalityNineOuterRepair35
import CardinalityNineOuterRepair36
import CardinalityNineOuterRepair37
import CardinalityNineOuterRepair38
import CardinalityNineOuterRepair39
import CardinalityNineOuterRepair40
import CardinalityNineOuterRepair41
import CardinalityNineOuterRepair42
import CardinalityNineOuterRepair43
import CardinalityNineOuterRepair44
import CardinalityNineOuterRepair45
import CardinalityNineOuterRepair46
import CardinalityNineOuterRepair47
import CardinalityNineOuterRepair48
import CardinalityNineOuterRepair49
import CardinalityNineOuterRepair50
import CardinalityNineOuterRepair51
import CardinalityNineOuterRepair52
import CardinalityNineOuterRepair53
import CardinalityNineOuterRepair54
import CardinalityNineOuterRepair55
import CardinalityNineOuterRepair56
import CardinalityNineOuterRepair57
import CardinalityNineOuterRepair58
import CardinalityNineOuterRepair59
import CardinalityNineOuterRepair60
import CardinalityNineOuterRepair61
import CardinalityNineOuterRepair62
import CardinalityNineOuterRepair63
import CardinalityNineOuterRepair64
import CardinalityNineOuterRepair65
import CardinalityNineOuterRepair66
import CardinalityNineOuterRepair67
import CardinalityNineOuterRepair68
import CardinalityNineOuterRepair69
import CardinalityNineOuterRepair70
import CardinalityNineOuterRepair71
import CardinalityNineOuterRepair72
import CardinalityNineOuterRepair73
import CardinalityNineOuterRepair74
import CardinalityNineOuterRepair75
import CardinalityNineOuterRepair76
import CardinalityNineOuterRepair77
import CardinalityNineOuterRepair78
import CardinalityNineOuterRepair79
import CardinalityNineOuterRepair80
import CardinalityNineOuterRepair81
import CardinalityNineOuterRepair82
import CardinalityNineOuterRepair83
import CardinalityNineOuterRepair84
import CardinalityNineOuterRepair85
import CardinalityNineOuterRepair86
import CardinalityNineOuterRepair87
import CardinalityNineOuterRepair88
import CardinalityNineOuterRepair89
import CardinalityNineOuterRepair90
import CardinalityNineOuterRepair91
import CardinalityNineOuterRepair92
import CardinalityNineOuterRepair93
import CardinalityNineOuterRepair94
import CardinalityNineOuterRepair95
import CardinalityNineOuterRepair96
import CardinalityNineOuterRepair97
import CardinalityNineOuterRepair98
import CardinalityNineOuterRepair99
import CardinalityNineOuterRepair100
import CardinalityNineOuterRepair101
import CardinalityNineOuterRepair102
import CardinalityNineOuterRepair103
import CardinalityNineOuterRepair104
import CardinalityNineOuterRepair105
import CardinalityNineOuterRepair106
import CardinalityNineOuterRepair107
import CardinalityNineOuterRepair108
import CardinalityNineOuterRepair109
import CardinalityNineOuterRepair110
import CardinalityNineOuterRepair111
import CardinalityNineOuterRepair112
import CardinalityNineOuterRepair113
import CardinalityNineOuterRepair114
import CardinalityNineOuterRepair115
import CardinalityNineOuterRepair116
import CardinalityNineOuterRepair117
import CardinalityNineOuterRepair118
import CardinalityNineOuterRepair119
import CardinalityNineOuterRepair120
import CardinalityNineOuterRepair121
import CardinalityNineOuterRepair122
import CardinalityNineOuterRepair123
import CardinalityNineOuterRepair124
import CardinalityNineOuterRepair125
import CardinalityNineOuterRepair126
import CardinalityNineOuterRepair127
import CardinalityNineOuterRepair128
import CardinalityNineOuterRepair129
import CardinalityNineOuterRepair130
import CardinalityNineOuterRepair131
import CardinalityNineOuterRepair132
import CardinalityNineOuterRepair133
import CardinalityNineOuterRepair134
import CardinalityNineOuterRepair135
import CardinalityNineOuterRepair136
import CardinalityNineOuterRepair137
import CardinalityNineOuterRepair138
import CardinalityNineOuterRepair139
import CardinalityNineOuterRepair140
import CardinalityNineOuterRepair141
import CardinalityNineOuterRepair142

namespace UnionClosedBoundary
open Finset FiniteMask
open NineMask (OmissionShape omissionShapeChoices omissionShapeChoices_complete shapeSize_ge_length)
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 85000
set_option maxHeartbeats 40000000

private def nineOuterBoards : List NineOuterBoard := [
  nineOuterRepairBoard0,
  nineOuterRepairBoard1,
  nineOuterRepairBoard2,
  nineOuterRepairBoard3,
  nineOuterRepairBoard4,
  nineOuterRepairBoard5,
  nineOuterRepairBoard6,
  nineOuterRepairBoard7,
  nineOuterRepairBoard8,
  nineOuterRepairBoard9,
  nineOuterRepairBoard10,
  nineOuterRepairBoard11,
  nineOuterRepairBoard12,
  nineOuterRepairBoard13,
  nineOuterRepairBoard14,
  nineOuterRepairBoard15,
  nineOuterRepairBoard16,
  nineOuterRepairBoard17,
  nineOuterRepairBoard18,
  nineOuterRepairBoard19,
  nineOuterRepairBoard20,
  nineOuterRepairBoard21,
  nineOuterRepairBoard22,
  nineOuterRepairBoard23,
  nineOuterRepairBoard24,
  nineOuterRepairBoard25,
  nineOuterRepairBoard26,
  nineOuterRepairBoard27,
  nineOuterRepairBoard28,
  nineOuterRepairBoard29,
  nineOuterRepairBoard30,
  nineOuterRepairBoard31,
  nineOuterRepairBoard32,
  nineOuterRepairBoard33,
  nineOuterRepairBoard34,
  nineOuterRepairBoard35,
  nineOuterRepairBoard36,
  nineOuterRepairBoard37,
  nineOuterRepairBoard38,
  nineOuterRepairBoard39,
  nineOuterRepairBoard40,
  nineOuterRepairBoard41,
  nineOuterRepairBoard42,
  nineOuterRepairBoard43,
  nineOuterRepairBoard44,
  nineOuterRepairBoard45,
  nineOuterRepairBoard46,
  nineOuterRepairBoard47,
  nineOuterRepairBoard48,
  nineOuterRepairBoard49,
  nineOuterRepairBoard50,
  nineOuterRepairBoard51,
  nineOuterRepairBoard52,
  nineOuterRepairBoard53,
  nineOuterRepairBoard54,
  nineOuterRepairBoard55,
  nineOuterRepairBoard56,
  nineOuterRepairBoard57,
  nineOuterRepairBoard58,
  nineOuterRepairBoard59,
  nineOuterRepairBoard60,
  nineOuterRepairBoard61,
  nineOuterRepairBoard62,
  nineOuterRepairBoard63,
  nineOuterRepairBoard64,
  nineOuterRepairBoard65,
  nineOuterRepairBoard66,
  nineOuterRepairBoard67,
  nineOuterRepairBoard68,
  nineOuterRepairBoard69,
  nineOuterRepairBoard70,
  nineOuterRepairBoard71,
  nineOuterRepairBoard72,
  nineOuterRepairBoard73,
  nineOuterRepairBoard74,
  nineOuterRepairBoard75,
  nineOuterRepairBoard76,
  nineOuterRepairBoard77,
  nineOuterRepairBoard78,
  nineOuterRepairBoard79,
  nineOuterRepairBoard80,
  nineOuterRepairBoard81,
  nineOuterRepairBoard82,
  nineOuterRepairBoard83,
  nineOuterRepairBoard84,
  nineOuterRepairBoard85,
  nineOuterRepairBoard86,
  nineOuterRepairBoard87,
  nineOuterRepairBoard88,
  nineOuterRepairBoard89,
  nineOuterRepairBoard90,
  nineOuterRepairBoard91,
  nineOuterRepairBoard92,
  nineOuterRepairBoard93,
  nineOuterRepairBoard94,
  nineOuterRepairBoard95,
  nineOuterRepairBoard96,
  nineOuterRepairBoard97,
  nineOuterRepairBoard98,
  nineOuterRepairBoard99,
  nineOuterRepairBoard100,
  nineOuterRepairBoard101,
  nineOuterRepairBoard102,
  nineOuterRepairBoard103,
  nineOuterRepairBoard104,
  nineOuterRepairBoard105,
  nineOuterRepairBoard106,
  nineOuterRepairBoard107,
  nineOuterRepairBoard108,
  nineOuterRepairBoard109,
  nineOuterRepairBoard110,
  nineOuterRepairBoard111,
  nineOuterRepairBoard112,
  nineOuterRepairBoard113,
  nineOuterRepairBoard114,
  nineOuterRepairBoard115,
  nineOuterRepairBoard116,
  nineOuterRepairBoard117,
  nineOuterRepairBoard118,
  nineOuterRepairBoard119,
  nineOuterRepairBoard120,
  nineOuterRepairBoard121,
  nineOuterRepairBoard122,
  nineOuterRepairBoard123,
  nineOuterRepairBoard124,
  nineOuterRepairBoard125,
  nineOuterRepairBoard126,
  nineOuterRepairBoard127,
  nineOuterRepairBoard128,
  nineOuterRepairBoard129,
  nineOuterRepairBoard130,
  nineOuterRepairBoard131,
  nineOuterRepairBoard132,
  nineOuterRepairBoard133,
  nineOuterRepairBoard134,
  nineOuterRepairBoard135,
  nineOuterRepairBoard136,
  nineOuterRepairBoard137,
  nineOuterRepairBoard138,
  nineOuterRepairBoard139,
  nineOuterRepairBoard140,
  nineOuterRepairBoard141,
  nineOuterRepairBoard142]

private def needsNineOuter (s : OmissionShape) : Bool :=
  decide (2 ≤ (shapeCoatoms 9 s).toFinset.card) &&
    (outerSlots s 7).any (fun d => (outerSlots s 6).any (fun a => decide (a|||d≠d)))

private theorem nineOuterBoards_cover : ∀ s ∈ (omissionShapeChoices 9 9 0).filter needsNineOuter,
    s∈nineOuterBoards.map NineOuterBoard.s := by decide +kernel

/-- A unique seven-member plus any six-member not contained in it.
The membership-rank atlas is checked on the original family. -/
theorem cardinalityWeighted_nine_one_seven_some_six_outside
    (F : Finset (Finset V)) (U D A : Finset V)
    (htop : U∈F) (hU : U.card=9) (hD : D∈F) (d7 : D.card=7)
    (hA : A∈F) (a6 : A.card=6) (out : ¬A⊆D)
    (hsub : ∀ W∈F, W⊆U) (hu : ∀ W∈F, ∀ B∈F, W∪B∈F)
    (hmin : ∀ W∈F, W.Nonempty → 3≤W.card) (oneD : ∀ W∈F,W.card=7→W=D)
    (o2 : 2≤(F.filter (fun W => W.card=8)).card)
    (_s2 : 2≤(F.filter (fun W => W.card=6)).card) :
    ∃ i : V, (∑ W∈F.filter (fun W => i∉W), (W.card+1))≤
      ∑ W∈F.filter (fun W => i∈W), W.card := by
  classical
  obtain ⟨E⟩ := encode_finite_omission_shape 9 (by decide) F U htop hU hsub hu
  have fil : F.filter (fun A => A.card+1=9) = F.filter (fun A => A.card=8) := by
    ext A
    simp only [mem_filter, show ∀ k : Nat, k+1=9 ↔ k=8 from by intro k; omega]
  have iso : (shapeCoatoms 9 E.shape).toFinset = (F.filter (fun A => A.card=8)).image E.f := by
    ext a
    rw [List.mem_toFinset, E.octic, fil]
  have hC : 2 ≤ (shapeCoatoms 9 E.shape).toFinset.card := by
    rw [iso,card_image_of_injOn (fun _ w _ v q =>
      E.inj _ (hsub _ (mem_filter.mp w).1) _ (hsub _ (mem_filter.mp v).1) q)]
    exact o2
  have D7 : E.f D∈outerSlots E.shape 7 :=
    nineOuter_mem_slots _ _ _ (E.bound D) ((E.rank D (hsub D hD)).trans d7) (E.allowed D hD)
  have A6 : E.f A∈outerSlots E.shape 6 :=
    nineOuter_mem_slots _ _ _ (E.bound A) ((E.rank A (hsub A hA)).trans a6) (E.allowed A hA)
  have qa : E.f A|||E.f D≠E.f D := by
    intro q
    apply out
    exact union_eq_right.mp (E.inj _ (union_subset (hsub A hA) (hsub D hD)) _ (hsub D hD)
      ((E.join A D).trans q))
  have sup : needsNineOuter E.shape = true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true hC,List.any_eq_true.mpr ⟨_,D7, List.any_eq_true.mpr ⟨_,A6,decide_eq_true qa⟩⟩⟩
  have len : E.shape.length≤9 := (shapeSize_ge_length _ E.pos).trans_eq E.size
  have here : E.shape ∈ (omissionShapeChoices 9 9 0).filter needsNineOuter :=
    List.mem_filter.mpr ⟨omissionShapeChoices_complete E.shape 9 9 0 E.size len E.pos E.order (by simp),sup⟩
  obtain ⟨B,_,eq⟩ := List.mem_map.mp (nineOuterBoards_cover E.shape here)
  exact cardinalityWeighted_nine_outer_board E B eq.symm hD d7 hA a6 out hsub hu hmin oneD

#print axioms cardinalityWeighted_nine_one_seven_some_six_outside
end UnionClosedBoundary
