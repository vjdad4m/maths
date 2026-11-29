import CardinalitySevenBridge

namespace UnionClosedBoundary.Search.Seven

open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def checkHorn (h : Mask × Mask × Mask) : Bool := maskMeet h.1 h.2.1 == h.2.2

private theorem horn_ok_0 : hornChunk0.all checkHorn = true := by decide +kernel
private theorem horn_ok_1 : hornChunk1.all checkHorn = true := by decide +kernel
private theorem horn_ok_2 : hornChunk2.all checkHorn = true := by decide +kernel
private theorem horn_ok_3 : hornChunk3.all checkHorn = true := by decide +kernel
private theorem horn_ok_4 : hornChunk4.all checkHorn = true := by decide +kernel
private theorem horn_ok_5 : hornChunk5.all checkHorn = true := by decide +kernel
private theorem horn_ok_6 : hornChunk6.all checkHorn = true := by decide +kernel
private theorem horn_ok_7 : hornChunk7.all checkHorn = true := by decide +kernel
private theorem horn_ok_8 : hornChunk8.all checkHorn = true := by decide +kernel
private theorem horn_ok_9 : hornChunk9.all checkHorn = true := by decide +kernel
private theorem horn_ok_10 : hornChunk10.all checkHorn = true := by decide +kernel
private theorem horn_ok_11 : hornChunk11.all checkHorn = true := by decide +kernel
private theorem horn_ok_12 : hornChunk12.all checkHorn = true := by decide +kernel
private theorem horn_ok_13 : hornChunk13.all checkHorn = true := by decide +kernel
private theorem horn_ok_14 : hornChunk14.all checkHorn = true := by decide +kernel
private theorem horn_ok_15 : hornChunk15.all checkHorn = true := by decide +kernel
private theorem horn_ok_16 : hornChunk16.all checkHorn = true := by decide +kernel
private theorem horn_ok_17 : hornChunk17.all checkHorn = true := by decide +kernel
private theorem horn_ok_18 : hornChunk18.all checkHorn = true := by decide +kernel
private theorem horn_ok_19 : hornChunk19.all checkHorn = true := by decide +kernel
private theorem horn_ok_20 : hornChunk20.all checkHorn = true := by decide +kernel
private theorem horn_ok_21 : hornChunk21.all checkHorn = true := by decide +kernel
private theorem horn_ok_22 : hornChunk22.all checkHorn = true := by decide +kernel
private theorem horn_ok_23 : hornChunk23.all checkHorn = true := by decide +kernel
private theorem horn_ok_24 : hornChunk24.all checkHorn = true := by decide +kernel
private theorem horn_ok_25 : hornChunk25.all checkHorn = true := by decide +kernel
private theorem horn_ok_26 : hornChunk26.all checkHorn = true := by decide +kernel
private theorem horn_ok_27 : hornChunk27.all checkHorn = true := by decide +kernel
private theorem horn_ok_28 : hornChunk28.all checkHorn = true := by decide +kernel
private theorem horn_ok_29 : hornChunk29.all checkHorn = true := by decide +kernel
private theorem horn_ok_30 : hornChunk30.all checkHorn = true := by decide +kernel
private theorem horn_ok_31 : hornChunk31.all checkHorn = true := by decide +kernel
private theorem horn_ok_32 : hornChunk32.all checkHorn = true := by decide +kernel
private theorem horn_ok_33 : hornChunk33.all checkHorn = true := by decide +kernel
private theorem horn_ok_34 : hornChunk34.all checkHorn = true := by decide +kernel
private theorem horn_ok_35 : hornChunk35.all checkHorn = true := by decide +kernel
private theorem horn_ok_36 : hornChunk36.all checkHorn = true := by decide +kernel
private theorem horn_ok_37 : hornChunk37.all checkHorn = true := by decide +kernel
private theorem horn_ok_38 : hornChunk38.all checkHorn = true := by decide +kernel
private theorem horn_ok_39 : hornChunk39.all checkHorn = true := by decide +kernel
private theorem horn_ok_40 : hornChunk40.all checkHorn = true := by decide +kernel
private theorem horn_ok_41 : hornChunk41.all checkHorn = true := by decide +kernel

private theorem append_horns (L : List (Array (Mask × Mask × Mask)))
    (A : Array (Mask × Mask × Mask))
    (hA : A.all checkHorn = true)
    (hL : ∀ B ∈ L, B.all checkHorn = true) :
    (L.foldl (· ++ ·) A).all checkHorn = true := by
  induction L generalizing A with
  | nil => exact hA
  | cons B L ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [Array.all_append, hA, hL B (List.Mem.head _)]
      rfl
    · intro X hx
      exact hL X (List.Mem.tail _ hx)

theorem horn_table_check : sys.horns.all checkHorn = true := by
  change ((#[hornChunk0,hornChunk1,hornChunk2,hornChunk3,hornChunk4,hornChunk5,hornChunk6,hornChunk7,hornChunk8,hornChunk9,hornChunk10,hornChunk11,hornChunk12,hornChunk13,hornChunk14,hornChunk15,hornChunk16,hornChunk17,hornChunk18,hornChunk19,hornChunk20,hornChunk21,hornChunk22,hornChunk23,hornChunk24,hornChunk25,hornChunk26,hornChunk27,hornChunk28,hornChunk29,hornChunk30,hornChunk31,hornChunk32,hornChunk33,hornChunk34,hornChunk35,hornChunk36,hornChunk37,hornChunk38,hornChunk39,hornChunk40,hornChunk41]).foldl (· ++ ·) #[]).all checkHorn = true
  rw [← Array.foldl_toList]
  apply append_horns
  · decide +kernel
  · intro B hB
    change B ∈ [hornChunk0,hornChunk1,hornChunk2,hornChunk3,hornChunk4,hornChunk5,hornChunk6,hornChunk7,hornChunk8,hornChunk9,hornChunk10,hornChunk11,hornChunk12,hornChunk13,hornChunk14,hornChunk15,hornChunk16,hornChunk17,hornChunk18,hornChunk19,hornChunk20,hornChunk21,hornChunk22,hornChunk23,hornChunk24,hornChunk25,hornChunk26,hornChunk27,hornChunk28,hornChunk29,hornChunk30,hornChunk31,hornChunk32,hornChunk33,hornChunk34,hornChunk35,hornChunk36,hornChunk37,hornChunk38,hornChunk39,hornChunk40,hornChunk41] at hB
    simp only [ List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact horn_ok_0
    · exact horn_ok_1
    · exact horn_ok_2
    · exact horn_ok_3
    · exact horn_ok_4
    · exact horn_ok_5
    · exact horn_ok_6
    · exact horn_ok_7
    · exact horn_ok_8
    · exact horn_ok_9
    · exact horn_ok_10
    · exact horn_ok_11
    · exact horn_ok_12
    · exact horn_ok_13
    · exact horn_ok_14
    · exact horn_ok_15
    · exact horn_ok_16
    · exact horn_ok_17
    · exact horn_ok_18
    · exact horn_ok_19
    · exact horn_ok_20
    · exact horn_ok_21
    · exact horn_ok_22
    · exact horn_ok_23
    · exact horn_ok_24
    · exact horn_ok_25
    · exact horn_ok_26
    · exact horn_ok_27
    · exact horn_ok_28
    · exact horn_ok_29
    · exact horn_ok_30
    · exact horn_ok_31
    · exact horn_ok_32
    · exact horn_ok_33
    · exact horn_ok_34
    · exact horn_ok_35
    · exact horn_ok_36
    · exact horn_ok_37
    · exact horn_ok_38
    · exact horn_ok_39
    · exact horn_ok_40
    · exact horn_ok_41

theorem horn_table_correct (i : Nat) (h : Mask × Mask × Mask)
    (hi : sys.horns[i]? = some h) : maskMeet h.1 h.2.1 = h.2.2 := by
  have hm : h ∈ sys.horns := Array.mem_of_getElem? hi
  exact beq_iff_eq.mp ((Array.all_eq_true_iff_forall_mem.mp (show (sys.horns.all checkHorn = true) from horn_table_check)) h hm)

theorem membership_valid_horns (F : Finset (Finset (Fin 7)))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∀ (i : Nat) (h : Mask × Mask × Mask),
      sys.horns[i]? = some h → membership F h.1 = true →
        membership F h.2.1 = true → membership F h.2.2 = true := by
  intro i h hi ha hb
  rw [← horn_table_correct i h hi]
  exact membership_horn F closed _ _ ha hb

theorem membership_valid_rows (F : Finset (Finset (Fin 7)))
    (hneg : ∀ k, score F k < 0) :
    ∀ (i : Nat) (r : (Mask → ℤ) × ℤ),
      sys.rows[i]? = some r → actualRow r.1 (membership F) ≤ r.2 := by
  intro i r hi
  change (rows[i]?) = some r at hi
  unfold rows at hi
  rw [Array.getElem?_map] at hi
  let G := (#[1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,31,32,33,34,36,40,47,48,55,59,61,62,63,64,65,66,68,72,79,80,87,91,93,94,95,96,103,107,109,110,111,115,117,118,119,121,122,123,124,125,126,127] : Array Nat)
  change Option.map _ G[i]? = some r at hi
  cases he : G[i]? with
  | none => simp [he] at hi
  | some g =>
    rw [he, Option.map_some] at hi
    injection hi with hr
    subst r
    have hG : G.all (· < 128) = true := by decide +kernel
    have hg : g < 128 :=
      of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hG g (Array.mem_of_getElem? he))
    have h := actualRow_group_bound F (Fin.ofNat 128 g) hneg
    simpa [Fin.ofNat, Nat.mod_eq_of_lt hg] using h

#print axioms horn_table_correct
#print axioms membership_valid_horns
#print axioms membership_valid_rows

end UnionClosedBoundary.Search.Seven
