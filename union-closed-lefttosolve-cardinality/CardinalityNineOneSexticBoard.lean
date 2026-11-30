import CardinalityNineScoresByProfile
import CardinalityNineOcticSexticLabels

namespace UnionClosedBoundary.NineMask

def octicMaskOf (i : ℕ) : ℕ := 511 ^^^ (1 <<< i)
def markedOctics (p j : ℕ) : List ℕ :=
  ((List.range 9).filter fun i => (twoPartMark p j).testBit i).map octicMaskOf

def sexticHigh (p j : ℕ) : List ℕ := 511 :: 63 :: markedOctics p j

def sexticAllowed (H : List ℕ) (pentics : Option (List ℕ)) (a : ℕ) : Bool :=
  H.contains a || (decide (width a ≤ 5) &&
    (width a != 5 || (pentics.map (·.contains a)).getD true))

def sexticPentics (p j : ℕ) : List ℕ :=
  let H := sexticHigh p j
  (List.range 512).filter (fun a => width a == 5 &&
    genericCompatible H (sexticAllowed H none) a 0)

abbrev OneSexticWitness := ℕ × List (List ℕ)

structure OneSexticBoard where
  pentics : Option (List ℕ)
  main : OneSexticWitness
  anchor : ℕ → OneSexticWitness

def oneSexticReplacement (p j : ℕ) (d : OneSexticBoard) (a : ℕ) : Prop :=
  (d.pentics.map (·.contains a)).getD true = true ∨
  profileCertificate (a :: sexticHigh p j) (sexticAllowed (a :: sexticHigh p j) none) true
    (d.anchor a).1 (d.anchor a).2

instance (p j : ℕ) (d : OneSexticBoard) (a : ℕ) :
    Decidable (oneSexticReplacement p j d a) := by unfold oneSexticReplacement; infer_instance

def oneSexticChecked (p j : ℕ) (d : OneSexticBoard) : Prop :=
    profileCertificate (sexticHigh p j) (sexticAllowed (sexticHigh p j) d.pentics) true d.main.1 d.main.2 ∧
    ∀ a ∈ sexticPentics p j, oneSexticReplacement p j d a

end UnionClosedBoundary.NineMask
