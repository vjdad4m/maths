import SmallOrderChecker

namespace UnionClosedBoundary.SmallOrder

def used (i a : Nat) : Bool := a.testBit i

def submask (a b : Nat) : Bool := (a &&& b) == a

def order (n a : Nat) : Nat := ((List.range n).filter (fun i => used i a)).length

def eligibleMasks (n : Nat) (core : List Nat) : Array Nat :=
  ((List.range (2^n)).filter fun a => order n a ≤ 5 &&
      (List.range n).all (fun i => !(used i a) || submask (core[i]?.getD 0) a)).toArray

def forced (core : List Nat) (a : Nat) : Bool := a == 0 || core.contains a

def rows (n : Nat) (masks : Array Nat) : Array Row :=
  ((List.range n).map fun i =>
    ((List.range masks.size).filterMap fun j =>
      let a := masks[j]?.getD 0
      let h := order n a
      let c : Int :=
        if used i a then -((n - h).choose (5 - h) : Int)
        else if h ≤ 4 then ((n - h - 1).choose (4 - h) : Int) else 0
      if c = 0 then none else some (j,c))).toArray

def horns (masks : Array Nat) (core : List Nat) : Array Horn :=
  ((List.range masks.size).flatMap fun i =>
    (List.range masks.size).filterMap fun j =>
      let a := masks[i]?.getD 0
      let b := masks[j]?.getD 0
      let c := a &&& b
      if i < j && c != a && c != b && !(forced core c) then
        ((List.range masks.size).find? fun k => masks[k]?.getD 0 == c).map (fun k => ⟨i,j,k⟩)
      else none).toArray

def giveProblem (n : Nat) (core : List Nat) : Constraints :=
  let masks := eligibleMasks n core
  ⟨horns masks core,rows n masks⟩

def giveMarks (n : Nat) (core : List Nat) : Marks :=
  let masks := eligibleMasks n core
  (List.range masks.size).filterMap fun j =>
    if forced core (masks[j]?.getD 0) then some (j,true) else none

end UnionClosedBoundary.SmallOrder
