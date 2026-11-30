import CardinalityNineSevenPacking
import CardinalityNineOneSeptNoSixBoard

namespace UnionClosedBoundary
open Finset NineMask

def packedSlot (i : ℕ) : ℕ := 1 <<< i

theorem packedSlot_info :
    ∀ i : Fin 9, packedSlot i.val < 512 ∧ width (packedSlot i.val) = 1 ∧
      bits (nineInterval i.val 1) = packedSlot i.val := by decide +kernel

theorem packedSlot_mem_interval (i : Fin 9) (l n : ℕ) :
    packedSlot i.val &&& bits (nineInterval l n) = packedSlot i.val ↔
      l ≤ i.val ∧ i.val < l+n := by
  have e := (packedSlot_info i).2.2.symm
  have s : bitset (packedSlot i.val) = {i} := by
    rw [e,bitset_bits]
    ext j
    simp only [nineInterval,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨a,b⟩
      exact Fin.ext (by omega)
    · rintro rfl
      omega
  constructor
  · intro h
    have u : (packedSlot i.val).testBit i.val = true := by
      have w : i ∈ bitset (packedSlot i.val) := by rw [s]; exact mem_singleton_self _
      exact (mem_filter.mp w).2
    have q := congrArg (fun a : ℕ => a.testBit i.val) h
    rw [Nat.testBit_and,u,Bool.true_and] at q
    have v : i ∈ bitset (bits (nineInterval l n)) := mem_filter.mpr ⟨mem_univ _,q⟩
    rw [bitset_bits] at v
    exact (mem_filter.mp v).2
  · intro h
    have u : (packedSlot i.val).testBit i.val = true := by
      have w : i ∈ bitset (packedSlot i.val) := by rw [s]; exact mem_singleton_self _
      exact (mem_filter.mp w).2
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases t : (packedSlot i.val).testBit j = true
    · have j9 : j < 9 := by
        by_contra! n9
        have b := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) n9
        rw [Nat.testBit_lt_two_pow ((packedSlot_info i).1.trans_le b)] at t
        contradiction
      let k : Fin 9 := ⟨j,j9⟩
      have km : k ∈ bitset (packedSlot i.val) := mem_filter.mpr ⟨mem_univ _,t⟩
      rw [s,mem_singleton] at km
      have eq : j = i.val := congrArg Fin.val km
      subst j
      have v : i ∈ bitset (bits (nineInterval l n)) := by
        rw [bitset_bits]
        exact mem_filter.mpr ⟨mem_univ _,h⟩
      simp only [u,Bool.true_and,(mem_filter.mp v).2]
    · have e : (packedSlot i.val).testBit j = false := by cases h : (packedSlot i.val).testBit j <;> simp_all
      simp [e]

def packedCoreOrder : List ℕ := [3,5,9,6,10,12]

theorem packed_core_two :
    ∀ i j : Fin 4, i ≠ j →
      packedSlot i.val ||| packedSlot j.val ∈ packedCoreOrder := by decide +kernel

theorem packed_core_rep :
    ∀ a ∈ packedCoreOrder, ∃ i j : Fin 4, i ≠ j ∧
      a = packedSlot i.val ||| packedSlot j.val ∧
      (∀ o : Fin 5, a < 2^o.val ↔ i.val < o.val ∧ j.val < o.val) := by decide +kernel

def packedCore (o k : ℕ) : List ℕ :=
  ((List.range 6).filter fun j => k.testBit j &&
    decide (packedCoreOrder[j]! < 2^o)).map fun j => packedCoreOrder[j]!

def packedSpokes (o : ℕ) (d : ℕ → ℕ) : List ℕ :=
  (List.range o).flatMap fun i =>
    (List.range (d i)).map fun j => packedSlot i ||| packedSlot (o+blockPrefix d i+j)

def packedMatch (o : ℕ) (d : ℕ → ℕ) (r : ℕ) : List ℕ :=
  (List.range r).map fun i =>
    packedSlot (o+blockPrefix d o+2*i) ||| packedSlot (o+blockPrefix d o+2*i+1)

def sevenPackedEdges (o : ℕ) (d : ℕ → ℕ) (r k : ℕ) : List ℕ :=
  packedCore o k ++ (packedSpokes o d ++ packedMatch o d r)

def sevenPackedHigh (o : ℕ) (d : ℕ → ℕ) (r k : ℕ) : List ℕ :=
  511 :: ((List.range o).map (fun i => 511 ^^^ packedSlot i) ++
    (sevenPackedEdges o d r k).map (fun a => 511 ^^^ a))

theorem bits_interval_two (l : ℕ) (cap : l+2 ≤ 9) :
    bits (nineInterval l 2) = packedSlot l ||| packedSlot (l+1) := by
  let i : Fin 9 := ⟨l,by omega⟩
  let j : Fin 9 := ⟨l+1,by omega⟩
  have q : nineInterval l 2 = nineInterval i.val 1 ∪ nineInterval j.val 1 := by
    ext x
    simp only [mem_union,nineInterval,mem_filter,mem_univ,true_and,i,j]
    omega
  rw [q,bits_union,(packedSlot_info i).2.2,(packedSlot_info j).2.2]

theorem packedPair_slotSet : ∀ i j : Fin 9, i ≠ j →
    packedSlot i.val ||| packedSlot j.val = bits ({i,j} : Finset (Fin 9)) := by decide +kernel

#print axioms packedSlot_info
#print axioms packedSlot_mem_interval
#print axioms packed_core_two
end UnionClosedBoundary
