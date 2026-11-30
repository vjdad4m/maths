import CardinalityBlockFiberRank
import CardinalityFiniteMask
import Mathlib.Tactic.NormNum

namespace UnionClosedBoundary
open Finset
open FiniteMask (decode code code_lt decode_code code_decode code_union code_test)

def fourFiberSizes (c : ℕ) (i : Fin 4) : ℕ := if i=0 then c else 1

def fourFiberRank (a : ℕ) : ℤ :=
  (if a.testBit 0 then 1 else 0) + (if a.testBit 1 then 1 else 0) +
    (if a.testBit 2 then 1 else 0) + (if a.testBit 3 then 1 else 0)

def fourFiberTail (a : ℕ) : ℤ :=
  (if a.testBit 1 then 1 else 0) + (if a.testBit 2 then 1 else 0) +
    (if a.testBit 3 then 1 else 0)

def fourFiberForm (c r : ℕ) (a : ℕ) : ℤ :=
  (2*fourFiberRank a-4)*((r:ℤ) + (if a.testBit 0 then (c:ℤ) else 0) + fourFiberTail a)
  - (4-fourFiberRank a)

def fourFiberBoard (m : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range 16).map (fun a => if m.testBit a then f a else 0)).sum

def fourFiberBad (m : ℕ) : Bool :=
  let a := fourFiberBoard m (fourFiberForm 0 0)
  let b := fourFiberBoard m (fourFiberForm 1 0)
  let d := fourFiberBoard m (fourFiberForm 2 1)
  let p := fourFiberBoard m (fourFiberForm 2 0)
  let q := fourFiberBoard m (fourFiberForm 3 1)
  decide (b<a ∨ d<a ∨ p<0 ∨ q<0)

def fourFiberCounter (m : ℕ) : Bool :=
  fourFiberBad m && ((List.range 16).all fun a =>
     !m.testBit a || ((List.range 16).all fun b =>
          !m.testBit b || m.testBit (a ||| b)))

def fourFiberSweep (start len : ℕ) : Bool :=
  (List.range len).all (fun i => !fourFiberCounter (start+i))

theorem fourFiberSweep_restrict {start len m : ℕ}
    (s : fourFiberSweep start len=true) (lo : start≤m) (hi : m<start+len) :
    fourFiberCounter m=false := by
  have q := List.all_eq_true.mp s (m-start) (List.mem_range.mpr (by omega))
  rwa [show start+(m-start)=m from by omega,Bool.not_eq_true'] at q

end UnionClosedBoundary
