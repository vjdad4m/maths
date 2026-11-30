import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 25000000

private theorem rank12Quick0 : ∀ a : Fin 1024, rank10Quick a.val = rank 12 a.val := by
  decide +kernel

private theorem rank12Quick1 :
    ∀ a : Fin 1024, rank10Quick (1024+a.val) = rank 12 (1024+a.val) := by
  decide +kernel

private theorem rank12Quick2 :
    ∀ a : Fin 1024, rank10Quick (2048+a.val) = rank 12 (2048+a.val) := by
  decide +kernel

private theorem rank12Quick3 :
    ∀ a : Fin 1024, rank10Quick (3072+a.val) = rank 12 (3072+a.val) := by
  decide +kernel

theorem rank12Quick_eq (a : ℕ) (h : a < 4096) : rank10Quick a = rank 12 a := by
  by_cases x : a < 1024
  · exact rank12Quick0 ⟨a,x⟩
  · by_cases y : a < 2048
    · have hi : a-1024 < 1024 := by omega
      have num : 1024+(a-1024)=a := by omega
      simpa only [num] using rank12Quick1 ⟨a-1024,hi⟩
    · by_cases z : a < 3072
      · have hi : a-2048 < 1024 := by omega
        have num : 2048+(a-2048)=a := by omega
        simpa only [num] using rank12Quick2 ⟨a-2048,hi⟩
      · have hi : a-3072 < 1024 := by omega
        have num : 3072+(a-3072)=a := by omega
        simpa only [num] using rank12Quick3 ⟨a-3072,hi⟩

/-- Reduce a twelve-bit slot audit to sixteen blocks. Splitting the
closed computation keeps the kernel's memory use bounded. -/
theorem binary_twelve_slots_of_tiles (s : OmissionShape) (m : ℕ)
    (tiles : ∀ c : Fin 16, ∀ a : Fin 256,
      m.testBit (c.val*256+a.val)=shapeLPSlot 12 s (c.val*256+a.val)) :
    binaryLPSlots 12 s m := by
  intro x
  have xlt := x.isLt
  let c : Fin 16 := ⟨x.val/256,by omega⟩
  let a : Fin 256 := ⟨x.val%256,Nat.mod_lt _ (by decide)⟩
  have e : c.val*256+a.val=x.val := by dsimp [c,a]; omega
  simpa only [e] using tiles c a

/-- Kernel-fast exact replay of the ordinary union-and-score certificate
on a twelve-point omission profile. -/
def binaryTwelveFastLower (mask : ℕ) (L : ShapeLPCombo 12) : ℤ :=
  let t := LPBin.build 12 (sparseCombo L)
  let T := L.filterMap lpScoreRow
  let all := lpWeightSum T
  ∑ a ∈ range 4096, if mask.testBit a then
    let r := rank10Quick a
    min 0 (t.get 12 a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*all)
  else 0

theorem binaryTwelveFastLower_eq (mask : ℕ) (L : ShapeLPCombo 12) :
    binaryTwelveFastLower mask L = binaryGenericLower 12 mask L := by
  unfold binaryTwelveFastLower binaryGenericLower
  apply sum_congr rfl
  intro a ha
  rw [rank12Quick_eq a (mem_range.mp ha)]

theorem lpPass_from_twelveFast (s : OmissionShape) (H : List ℕ) (S : List (ℕ×Bool))
    (L : ShapeLPCombo 12) (m : ℕ) (mask : binaryLPSlots 12 s m)
    (legal : L.all (fun p => lpRowLegal H S p.2)=true)
    (gap : lpComboRhs L < binaryTwelveFastLower m L) :
    lpPass s H S L :=
  lpPass_from_binaryGeneric s H S L m mask legal (binaryTwelveFastLower_eq m L ▸ gap)

#print axioms rank12Quick_eq
#print axioms lpPass_from_twelveFast
end UnionClosedBoundary.FiniteMask
