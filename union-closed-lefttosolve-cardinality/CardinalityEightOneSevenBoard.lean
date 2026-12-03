import CardinalityEightMaskTools

namespace UnionClosedBoundary.EightOneSeven
open Finset

def highGood (a b : ℕ) : Bool :=
  let w := a ||| b
  w == 127 || w == 255

def highBoard : List ℕ := (List.range 256).filter fun a =>
  width a == 6 && a != 159 && highGood 159 a

def canMeet (S : Finset ℕ) (a b : ℕ) : Bool :=
  let w := a ||| b
  decide (width w ≤ 5 ∨ w ∈ insert 159 S ∨ w = 127 ∨ w = 255)

def lowBoard (S : Finset ℕ) (r : ℕ) : List ℕ :=
  (List.range 256).filter fun a => width a == r &&
    canMeet S a 159 && ((highBoard.filter (· ∈ S)).all (canMeet S a))

def validProfile (S : Finset ℕ) : Bool :=
  (highBoard.filter (· ∈ S)).all fun a =>
    (highBoard.filter (· ∈ S)).all fun b =>
      a == b || highGood a b

def goodBounds (S : Finset ℕ) (t q : ℕ) : Bool :=
  !validProfile S || (!searchClique (canMeet S) 256 (t+1) (lowBoard S 3) &&
    !searchClique (canMeet S) 256 (q+1) (lowBoard S 4))

def profiles (r : ℕ) := highBoard.toFinset.powersetCard r

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem highCap : searchClique highGood highBoard.length 6 highBoard = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps1 : ∀ S ∈ profiles 1, goodBounds S 14 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps2 : ∀ S ∈ profiles 2, goodBounds S 11 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps3 : ∀ S ∈ profiles 3, goodBounds S 11 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps4 : ∀ S ∈ profiles 4, goodBounds S 11 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem caps5 : ∀ S ∈ profiles 5, goodBounds S 15 15 = true := by decide +kernel

#print axioms caps5
end UnionClosedBoundary.EightOneSeven
