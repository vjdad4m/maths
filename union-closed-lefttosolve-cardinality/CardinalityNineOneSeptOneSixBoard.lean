import CardinalityNineOneSeptNoSixBoard
import CardinalityNineTwoAnchorsSeven

namespace UnionClosedBoundary.NineMask

def oneSeptSexticAllow (H : List ℕ) (more : Bool) (fives : Option (List ℕ)) (a : ℕ) : Bool :=
  H.contains a || (width a == 6 && more) ||
    (decide (width a ≤ 5) && (width a != 5 || (fives.map (·.contains a)).getD true))

def oneSeptSexticHigh (p j a : ℕ) : List ℕ := a :: septNoSixHigh p j

def firstSexticAnchors (p j : ℕ) : List ℕ :=
  let H := septNoSixHigh p j
  (allPrefixCodes [(0,p),(p,7-p),(7,j),(7+j,2-j)]).filter fun a =>
    width a == 6 && genericCompatible H (oneSeptSexticAllow H true none) a 0

def nextPenticAnchors (p j a : ℕ) : List ℕ :=
  let H := oneSeptSexticHigh p j a
  (rankTwoAnchorCodes 7 p j a).filter fun b =>
    width b == 5 && genericCompatible H (oneSeptSexticAllow H false none) b 0

structure SeptSexticBoard where
  more : Bool
  fives : Option (List ℕ)
  core : SeptFiveWitness
  second : ℕ → SeptFiveWitness

def septSexticExtension (p j a : ℕ) (data : SeptSexticBoard) (b : ℕ) : Prop :=
  (data.fives.map (·.contains b)).getD true = true ∨
    profileCertificate (b :: oneSeptSexticHigh p j a)
      (oneSeptSexticAllow (b :: oneSeptSexticHigh p j a) false none) true
      (data.second b).1 (data.second b).2

instance (p j a : ℕ) (d : SeptSexticBoard) (b : ℕ) :
    Decidable (septSexticExtension p j a d b) := by unfold septSexticExtension; infer_instance

def septSexticCheckedAt (p j a : ℕ) (d : SeptSexticBoard) : Prop :=
  profileCertificate (oneSeptSexticHigh p j a) (oneSeptSexticAllow (oneSeptSexticHigh p j a) d.more d.fives)
    true d.core.1 d.core.2 ∧
  (d.fives = none ∨ d.fives = some [] ∨ d.fives = some [127 &&& a]) ∧
  ∀ b ∈ nextPenticAnchors p j a, septSexticExtension p j a d b

def SeptSexticChecked (p j : ℕ) (table : ℕ → SeptSexticBoard) : Prop :=
  ∀ a ∈ firstSexticAnchors p j, septSexticCheckedAt p j a (table a)

end UnionClosedBoundary.NineMask
