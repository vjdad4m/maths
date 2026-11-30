import CardinalityNineOmissionShape
import CardinalityNineEraseMasks

namespace UnionClosedBoundary.NineMask
open Finset
variable {V : Type*} [DecidableEq V]

theorem slot_of_point (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding F U)
    (x : V) (xu : x ∈ U) : ∃ i : Fin 9, E.f {x} = packedSlot i.val := by
  have wh := E.rank _ (singleton_subset_iff.mpr xu)
  rw [card_singleton] at wh
  obtain ⟨i,hi,h⟩ := List.mem_map.mp (singleton_mask_is_flag (E.f {x}) (List.mem_range.mpr (E.bound _)) wh)
  exact ⟨⟨i,List.mem_range.mp hi⟩,h.symm⟩

theorem point_of_slot (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding F U)
    (i : Fin 9) : ∃ x ∈ U, E.f {x} = packedSlot i.val := by
  obtain ⟨A,aU,h⟩ := E.surj _ (packedSlot_info i).1
  have e := E.rank _ aU
  rw [h,(packedSlot_info i).2.1] at e
  obtain ⟨x,rfl⟩ := card_eq_one.mp e.symm
  exact ⟨x,aU (mem_singleton_self x),h⟩

theorem slot_or_iff (i : Fin 9) (a : ℕ) :
    packedSlot i.val ||| a = a ↔ a.testBit i.val = true := by
  constructor
  · intro h
    have w := congrArg (fun a : ℕ => a.testBit i.val) h
    rwa [Nat.testBit_or,packedSlot,testBit_flag,decide_eq_true rfl,Bool.true_or,eq_comm] at w
  · intro hi
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or,packedSlot,testBit_flag]
    by_cases e : i.val=j
    · subst j
      simp [hi]
    · simp [e]

theorem mem_point_iff_bit {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding F U) (x : V) (xu : x ∈ U)
    (i : Fin 9) (xi : E.f {x} = packedSlot i.val) (A : Finset V) (aU : A ⊆ U) :
    x ∈ A ↔ (E.f A).testBit i.val = true := by
  rw [← slot_or_iff,← xi,← E.join]
  constructor
  · intro h
    have e : ({x} : Finset V) ∪ A = A := union_eq_right.mpr (singleton_subset_iff.mpr h)
    rw [e]
  · intro h
    have eq := E.inj _ (union_subset (singleton_subset_iff.mpr xu) aU) _ aU h
    exact eq ▸ mem_union_left A (mem_singleton_self x)

def shapeRegionMask (s : OmissionShape) (k : ℕ) : ℕ := shapeCoreMask s k ||| shapeLeafMask s k

theorem full_mask_bit : ∀ i : Fin 9, (511:ℕ).testBit i.val = true := by decide +kernel

/-- An included bit from a region's core forces every bit of that region
to be included in a mask allowed by the omission normal form. -/
theorem shapeAllows_bit_implication (s : OmissionShape) (a k : ℕ) (hk : k < s.length)
    (h : shapeAllows s a = true) (i j : Fin 9)
    (hi : (shapeCoreMask s k).testBit i.val = true)
    (hj : (shapeRegionMask s k).testBit j.val = true)
    (ai : a.testBit i.val = true) : a.testBit j.val = true := by
  have g := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  have hmiss : (shapeCoreMask s k &&& (511 ^^^ a)) ≠ shapeCoreMask s k := by
    intro e
    have b := congrArg (fun v : ℕ => v.testBit i.val) e
    simp only [Nat.testBit_and,Nat.testBit_xor,full_mask_bit,ai,hi] at b
    contradiction
  have q : shapeRegionMask s k &&& (511 ^^^ a) = 0 := by
    rcases Bool.or_eq_true_iff.mp g with e|e
    · exact beq_iff_eq.mp e
    · exact False.elim (hmiss (beq_iff_eq.mp e))
  have b := congrArg (fun a : ℕ => a.testBit j.val) q
  rw [Nat.testBit_and,Nat.testBit_xor,full_mask_bit,hj,Bool.true_and] at b
  cases j' : a.testBit j.val <;> simp_all

theorem shape_core_bit_region (s : OmissionShape) (k : ℕ) (i : Fin 9)
    (h : (shapeCoreMask s k).testBit i.val = true) :
    (shapeRegionMask s k).testBit i.val = true := by
  simp [shapeRegionMask,Nat.testBit_or,h]

#print axioms mem_point_iff_bit
#print axioms shapeAllows_bit_implication
end UnionClosedBoundary.NineMask
