import CardinalityNineOneSeptOneSixBoard
import CardinalityNineEraseMasks

namespace UnionClosedBoundary.NineMask

def innerSixMarker (p x y : ℕ) : ℕ := (2^x-1) ||| ((2^y-1) <<< p)

def innerSeptHigh (p j x y : ℕ) : List ℕ :=
  septNoSixHigh p j ++ masksDeletingOne 127 (innerSixMarker p x y)

def innerSeptPentics (p j x y : ℕ) : List ℕ :=
  let H := innerSeptHigh p j x y
  (rankTwoAnchorCodes 7 p j (innerSixMarker p x y)).filter (fun a =>
    width a == 5 && genericCompatible H (oneSeptSexticAllow H false none) a 0)

def innerSeptExt (p j x y : ℕ) (d : SeptSexticBoard) (a : ℕ) : Prop :=
  (d.fives.map (·.contains a)).getD true = true ∨
  profileCertificate (a :: innerSeptHigh p j x y)
    (oneSeptSexticAllow (a :: innerSeptHigh p j x y) false none) true (d.second a).1 (d.second a).2

instance (p j x y : ℕ) (d : SeptSexticBoard) (a : ℕ) :
    Decidable (innerSeptExt p j x y d a) := by unfold innerSeptExt; infer_instance

def innerSeptCheckedAt (p j x y : ℕ) (d : SeptSexticBoard) : Prop :=
  profileCertificate (innerSeptHigh p j x y) (oneSeptSexticAllow (innerSeptHigh p j x y) false d.fives)
    true d.core.1 d.core.2 ∧
  (d.fives = none ∨ d.fives = some [] ∨ d.fives = some [127 ^^^ innerSixMarker p x y]) ∧
  ∀ a ∈ innerSeptPentics p j x y, innerSeptExt p j x y d a

def innerSeptChecked (p j : ℕ) (table : ℕ → ℕ → SeptSexticBoard) : Prop :=
  ∀ x ∈ List.range (p+1), ∀ y ∈ List.range (7-p+1), 2 ≤ x+y →
    innerSeptCheckedAt p j x y (table x y)

end UnionClosedBoundary.NineMask
