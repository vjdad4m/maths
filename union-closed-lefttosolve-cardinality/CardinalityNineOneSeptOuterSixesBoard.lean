import CardinalityNineOneSeptOneSixBoard
import CardinalityNineEraseMasks

namespace UnionClosedBoundary.NineMask

def firstOuterSixes (p j : ℕ) : List ℕ :=
  (firstSexticAnchors p j).filter (fun a => decide (127 < a))

def secondSexticAnchors (p j a : ℕ) : List ℕ :=
  let H := oneSeptSexticHigh p j a
  (rankTwoAnchorCodes 7 p j a).filter (fun b =>
    width b == 6 && a != b && genericCompatible H (oneSeptSexticAllow H true none) b 0)

def eligibleInnerMarkings (p j a : ℕ) : List ℕ :=
  let H := oneSeptSexticHigh p j a
  ((rankTwoAnchorCodes 7 p j a).map (fun u => 127 ^^^ u)).filter (fun y =>
    y != 0 && decide (y ≤ 127) &&
    (masksDeletingOne 127 y).all (fun b => genericCompatible H (oneSeptSexticAllow H true none) b 0))

def pairSeptHigh (p j a b : ℕ) : List ℕ := b :: oneSeptSexticHigh p j a
def mixedSeptHigh (p j a y : ℕ) : List ℕ := masksDeletingOne 127 y ++ oneSeptSexticHigh p j a

structure SeptOuterBoard where
  pair : ℕ → Option SeptFiveWitness
  mixed : ℕ → Option SeptFiveWitness

def checkSeptPair (p j a b : ℕ) (d : SeptOuterBoard) : Prop :=
  match d.pair b with
  | none => b ≤ 127
  | some w => profileCertificate (pairSeptHigh p j a b)
       (oneSeptSexticAllow (pairSeptHigh p j a b) true none) true w.1 w.2

instance (p j a b : ℕ) (d : SeptOuterBoard) : Decidable (checkSeptPair p j a b d) := by
  unfold checkSeptPair
  split <;> infer_instance

def pairSelector (p j a y : ℕ) (d : SeptOuterBoard) : Bool :=
  (masksDeletingOne 127 y).any (fun b =>
    (secondSexticAnchors p j a).contains b && (d.pair b).isSome)

def checkSeptMixed (p j a y : ℕ) (d : SeptOuterBoard) : Prop :=
  pairSelector p j a y d = true ∨
    match d.mixed y with
    | none => False
    | some w => profileCertificate (mixedSeptHigh p j a y)
         (oneSeptSexticAllow (mixedSeptHigh p j a y) false none) true w.1 w.2

instance (p j a y : ℕ) (d : SeptOuterBoard) : Decidable (checkSeptMixed p j a y d) := by
  unfold checkSeptMixed
  split <;> infer_instance

def septOuterCheckedAt (p j a : ℕ) (d : SeptOuterBoard) : Prop :=
  (∀ b ∈ secondSexticAnchors p j a, checkSeptPair p j a b d) ∧
  ∀ y ∈ eligibleInnerMarkings p j a, checkSeptMixed p j a y d

def septOuterChecked (p j : ℕ) (table : ℕ → SeptOuterBoard) : Prop :=
  ∀ a ∈ firstOuterSixes p j, septOuterCheckedAt p j a (table a)

end UnionClosedBoundary.NineMask
