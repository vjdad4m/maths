import CardinalityBlockFiberFourCheck
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace UnionClosedBoundary
open Finset
open FiniteMask (decode code code_lt decode_code code_decode code_union code_test)

private theorem in_decode_iff (a : ℕ) (i : Fin 4) :
    i∈decode 4 a ↔ a.testBit i.val=true := by simp [decode]

private theorem decode_rank (a : ℕ) : ((decode 4 a).card:ℤ)=fourFiberRank a := by
  classical
  rw [show decode 4 a=univ.filter (fun i : Fin 4 => a.testBit i.val=true) from rfl,
    ←Finset.sum_boole (fun i : Fin 4 => a.testBit i.val=true) univ]
  rw [Fin.sum_univ_four]
  rfl

private theorem decode_sizes (a c : ℕ) :
    ((∑ i∈decode 4 a, fourFiberSizes c i : ℕ):ℤ) =
      (if a.testBit 0 then (c:ℤ) else 0)+fourFiberTail a := by
  classical
  rw [show decode 4 a=univ.filter (fun i : Fin 4 => a.testBit i.val=true) from rfl, sum_filter]
  simp [Fin.sum_univ_four,fourFiberSizes,fourFiberTail]
  ring

theorem fourFiberForm_decode (c r a : ℕ) :
    fourFiberForm c r a = blockFiberWeight (fourFiberSizes c) r (decode 4 a) := by
  rw [blockFiberWeight_rank]
  dsimp
  rw [decode_rank,decode_sizes]
  unfold fourFiberForm
  ring

noncomputable def fourFiberFamilySlots (H : Finset (Finset (Fin 4))) : Finset (Fin 16) :=
  H.image fun Q => ⟨code Q,code_lt Q⟩

noncomputable def fourFiberFamilyCode (H : Finset (Finset (Fin 4))) : ℕ :=
  code (fourFiberFamilySlots H)

theorem fourFiberFamilyCode_lt (H : Finset (Finset (Fin 4))) :
    fourFiberFamilyCode H<65536 := code_lt _

theorem fourFiberFamilyCode_bit (H : Finset (Finset (Fin 4))) (a : ℕ) :
    (fourFiberFamilyCode H).testBit a=true ↔ ∃ Q∈H,code Q=a := by
  classical
  rw [fourFiberFamilyCode,code_test]
  constructor
  · rintro ⟨i,iH,eq⟩
    obtain ⟨Q,qH,rfl⟩ := mem_image.mp iH
    exact ⟨Q,qH,eq⟩
  · rintro ⟨Q,qH,rfl⟩
    exact ⟨⟨code Q,code_lt Q⟩,mem_image_of_mem _ qH,rfl⟩

theorem fourFiberFamilyCode_le (H : Finset (Finset (Fin 4))) (top : (univ : Finset (Fin 4))∈H) :
    32768≤fourFiberFamilyCode H := by
  have g := (fourFiberFamilyCode_bit H 15).mpr ⟨univ,top,FiniteMask.full_is_code 4⟩
  by_contra! h
  rw [Nat.testBit_lt_two_pow (i:=15) h] at g
  contradiction

theorem fourFiberFamilyClosed (H : Finset (Finset (Fin 4)))
    (hu : ∀ A∈H,∀ B∈H,A∪B∈H) :
    ((List.range 16).all (fun a => !(fourFiberFamilyCode H).testBit a ||
      ((List.range 16).all (fun b =>
        !(fourFiberFamilyCode H).testBit b || (fourFiberFamilyCode H).testBit (a ||| b)))))=true := by
  apply List.all_eq_true.mpr
  intro a _
  by_cases aH : (fourFiberFamilyCode H).testBit a=true
  · simp only [aH,Bool.not_true,Bool.false_or]
    apply List.all_eq_true.mpr
    intro b _
    by_cases bH : (fourFiberFamilyCode H).testBit b=true
    · simp only [bH,Bool.not_true,Bool.false_or]
      obtain ⟨A,aA,rfl⟩ := (fourFiberFamilyCode_bit H a).mp aH
      obtain ⟨B,bB,rfl⟩ := (fourFiberFamilyCode_bit H b).mp bH
      exact (fourFiberFamilyCode_bit H _).mpr ⟨A∪B,hu A aA B bB,code_union A B⟩
    · simp [Bool.eq_false_iff.mpr bH]
  · simp [Bool.eq_false_iff.mpr aH]

theorem fourFiberBoard_eq (H : Finset (Finset (Fin 4))) (f : ℕ → ℤ) :
    fourFiberBoard (fourFiberFamilyCode H) f=∑ Q∈H,f (code Q) := by
  classical
  let m := fourFiberFamilyCode H
  have image_eq : ((range 16).filter (fun a => m.testBit a=true))=H.image code := by
    ext a
    constructor
    · intro ai
      obtain ⟨Q,qH,e⟩ := (fourFiberFamilyCode_bit H a).mp (mem_filter.mp ai).2
      exact mem_image.mpr ⟨Q,qH,e⟩
    · intro ai
      obtain ⟨Q,qH,rfl⟩ := mem_image.mp ai
      exact mem_filter.mpr ⟨mem_range.mpr (code_lt Q),
        (fourFiberFamilyCode_bit H (code Q)).mpr ⟨Q,qH,rfl⟩⟩
  unfold fourFiberBoard
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range,←sum_filter,image_eq,
    sum_image (fun _ _ _ _ e => FiniteMask.code_injective e)]

theorem fourFiberBoard_forms (H : Finset (Finset (Fin 4))) (c r : ℕ) :
    fourFiberBoard (fourFiberFamilyCode H) (fourFiberForm c r)=
      ∑ Q∈H,blockFiberWeight (fourFiberSizes c) r Q := by
  rw [fourFiberBoard_eq]
  exact sum_congr rfl (fun _ _ => by rw [fourFiberForm_decode,decode_code])

#print axioms fourFiberBoard_forms
end UnionClosedBoundary
