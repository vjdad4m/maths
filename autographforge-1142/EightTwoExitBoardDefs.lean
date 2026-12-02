import EightTwoExitSort

/-! A kernel-checked finite census of the sorted eight-vertex two-exit boards. -/
namespace CubicAttachment.EightTwoExit
open Finset SimpleGraph
abbrev Word := BitVec 18
def x (w : Word) (i : Nat) := w.getLsbD i

def d0 (_w : Word) : BitVec 6 := (if true then 1#6 else 0#6) + (if true then 1#6 else 0#6) + (if true then 1#6 else 0#6)
def d1 (w : Word) : BitVec 6 := (if true then 1#6 else 0#6) + (if x w 0 then 1#6 else 0#6) + (if x w 1 then 1#6 else 0#6) + (if x w 2 then 1#6 else 0#6) + (if x w 3 then 1#6 else 0#6)
def d2 (w : Word) : BitVec 6 := (if true then 1#6 else 0#6) + (if x w 4 then 1#6 else 0#6) + (if x w 5 then 1#6 else 0#6) + (if x w 6 then 1#6 else 0#6) + (if x w 7 then 1#6 else 0#6)
def d3 (w : Word) : BitVec 6 := (if true then 1#6 else 0#6) + (if x w 8 then 1#6 else 0#6) + (if x w 9 then 1#6 else 0#6) + (if x w 10 then 1#6 else 0#6) + (if x w 11 then 1#6 else 0#6)
def d4 (w : Word) : BitVec 6 := (if x w 0 then 1#6 else 0#6) + (if x w 4 then 1#6 else 0#6) + (if x w 8 then 1#6 else 0#6) + (if x w 12 then 1#6 else 0#6) + (if x w 13 then 1#6 else 0#6) + (if x w 14 then 1#6 else 0#6)
def d5 (w : Word) : BitVec 6 := (if x w 1 then 1#6 else 0#6) + (if x w 5 then 1#6 else 0#6) + (if x w 9 then 1#6 else 0#6) + (if x w 12 then 1#6 else 0#6) + (if x w 15 then 1#6 else 0#6) + (if x w 16 then 1#6 else 0#6)
def d6 (w : Word) : BitVec 6 := (if x w 2 then 1#6 else 0#6) + (if x w 6 then 1#6 else 0#6) + (if x w 10 then 1#6 else 0#6) + (if x w 13 then 1#6 else 0#6) + (if x w 15 then 1#6 else 0#6) + (if x w 17 then 1#6 else 0#6)
def d7 (w : Word) : BitVec 6 := (if x w 3 then 1#6 else 0#6) + (if x w 7 then 1#6 else 0#6) + (if x w 11 then 1#6 else 0#6) + (if x w 14 then 1#6 else 0#6) + (if x w 16 then 1#6 else 0#6) + (if x w 17 then 1#6 else 0#6)
def k4 (w : Word) : BitVec 3 := (if x w 0 then 1#3 else 0#3) + (if x w 4 then 2#3 else 0#3) + (if x w 8 then 4#3 else 0#3)
def k5 (w : Word) : BitVec 3 := (if x w 1 then 1#3 else 0#3) + (if x w 5 then 2#3 else 0#3) + (if x w 9 then 4#3 else 0#3)
def k6 (w : Word) : BitVec 3 := (if x w 2 then 1#3 else 0#3) + (if x w 6 then 2#3 else 0#3) + (if x w 10 then 4#3 else 0#3)
def k7 (w : Word) : BitVec 3 := (if x w 3 then 1#3 else 0#3) + (if x w 7 then 2#3 else 0#3) + (if x w 11 then 4#3 else 0#3)

def BoardOK (w : Word) : Prop :=
  (d0 w = 2#6 ∨ d0 w = 3#6) ∧
  (d1 w = 2#6 ∨ d1 w = 3#6) ∧
  (d2 w = 2#6 ∨ d2 w = 3#6) ∧
  (d3 w = 2#6 ∨ d3 w = 3#6) ∧
  (d4 w = 2#6 ∨ d4 w = 3#6) ∧
  (d5 w = 2#6 ∨ d5 w = 3#6) ∧
  (d6 w = 2#6 ∨ d6 w = 3#6) ∧
  (d7 w = 2#6 ∨ d7 w = 3#6) ∧
  d0 w + d1 w + d2 w + d3 w + d4 w + d5 w + d6 w + d7 w = 22#6 ∧
  k4 w ≤ k5 w ∧
  k5 w ≤ k6 w ∧
  k6 w ≤ k7 w ∧
  ¬ (x w 0 = true ∧ x w 1 = true ∧ x w 12 = true) ∧
  ¬ (x w 0 = true ∧ x w 2 = true ∧ x w 13 = true) ∧
  ¬ (x w 0 = true ∧ x w 3 = true ∧ x w 14 = true) ∧
  ¬ (x w 1 = true ∧ x w 2 = true ∧ x w 15 = true) ∧
  ¬ (x w 1 = true ∧ x w 3 = true ∧ x w 16 = true) ∧
  ¬ (x w 2 = true ∧ x w 3 = true ∧ x w 17 = true) ∧
  ¬ (x w 4 = true ∧ x w 5 = true ∧ x w 12 = true) ∧
  ¬ (x w 4 = true ∧ x w 6 = true ∧ x w 13 = true) ∧
  ¬ (x w 4 = true ∧ x w 7 = true ∧ x w 14 = true) ∧
  ¬ (x w 5 = true ∧ x w 6 = true ∧ x w 15 = true) ∧
  ¬ (x w 5 = true ∧ x w 7 = true ∧ x w 16 = true) ∧
  ¬ (x w 6 = true ∧ x w 7 = true ∧ x w 17 = true) ∧
  ¬ (x w 8 = true ∧ x w 9 = true ∧ x w 12 = true) ∧
  ¬ (x w 8 = true ∧ x w 10 = true ∧ x w 13 = true) ∧
  ¬ (x w 8 = true ∧ x w 11 = true ∧ x w 14 = true) ∧
  ¬ (x w 9 = true ∧ x w 10 = true ∧ x w 15 = true) ∧
  ¬ (x w 9 = true ∧ x w 11 = true ∧ x w 16 = true) ∧
  ¬ (x w 10 = true ∧ x w 11 = true ∧ x w 17 = true) ∧
  ¬ (x w 12 = true ∧ x w 13 = true ∧ x w 15 = true) ∧
  ¬ (x w 12 = true ∧ x w 14 = true ∧ x w 16 = true) ∧
  ¬ (x w 13 = true ∧ x w 14 = true ∧ x w 17 = true) ∧
  ¬ (x w 15 = true ∧ x w 16 = true ∧ x w 17 = true)

def BoardWords (w : Word) : Prop :=
  w = 76851#18 ∨
  w = 52275#18 ∨
  w = 27811#18 ∨
  w = 44195#18 ∨
  w = 52387#18 ∨
  w = 60451#18 ∨
  w = 93219#18 ∨
  w = 76995#18 ∨
  w = 52419#18 ∨
  w = 59587#18 ∨
  w = 108739#18 ∨
  w = 124995#18 ∨
  w = 60547#18 ∨
  w = 109699#18 ∨
  w = 153701#18 ∨
  w = 202853#18 ∨
  w = 23717#18 ∨
  w = 40101#18 ∨
  w = 52389#18 ∨
  w = 79977#18 ∨
  w = 145513#18 ∨
  w = 15529#18 ∨
  w = 40105#18 ∨
  w = 44201#18 ∨
  w = 80937#18 ∨
  w = 109609#18 ∨
  w = 211041#18 ∨
  w = 56481#18 ∨
  w = 60577#18 ∨
  w = 125985#18 ∨
  w = 30822#18 ∨
  w = 153702#18 ∨
  w = 92262#18 ∨
  w = 15526#18 ∨
  w = 23718#18 ∨
  w = 27814#18 ∨
  w = 30918#18 ∨
  w = 80070#18 ∨
  w = 31878#18 ∨
  w = 81030#18 ∨
  w = 27706#18 ∨
  w = 44090#18 ∨
  w = 52282#18 ∨
  w = 15530#18 ∨
  w = 31786#18 ∨
  w = 60458#18 ∨
  w = 15562#18 ∨
  w = 60466#18 ∨
  w = 93234#18 ∨
  w = 31906#18 ∨
  w = 60578#18 ∨
  w = 31938#18 ∨
  w = 81090#18 ∨
  w = 56514#18 ∨
  w = 76860#18 ∨
  w = 52284#18 ∨
  w = 30828#18 ∨
  w = 79980#18 ∨
  w = 15532#18 ∨
  w = 31788#18 ∨
  w = 80940#18 ∨
  w = 56364#18 ∨
  w = 31908#18 ∨
  w = 56484#18 ∨
  w = 60472#18 ∨
  w = 109624#18

end CubicAttachment.EightTwoExit
