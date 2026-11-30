import CardinalityEightSexticOrbitData
import CardinalityEightThreeSexticCoreShapes

namespace UnionClosedBoundary.SexticOrbits
open Finset EightOneSeven TwoSexticQuartics ThreeSexticNormalize

def quarticLimit (n : ℕ) : ℕ :=
  if n = 5 then 21 else if n = 6 then 28 else if n = 7 then 33 else 39

def commonGap (S : Finset ℕ) : Prop :=
  ∃ k : Fin 8, ∀ a ∈ S, a.testBit k.val = false

instance (S : Finset ℕ) : Decidable (commonGap S) := by unfold commonGap; infer_instance

def quarticAudit (n i : ℕ) : Prop :=
  let S := profile n i
  (n = 7 ∧ commonGap S) ∨
    searchPairedClique (fun a b => allowed S (a ||| b)) 70 (quarticLimit n+1) (covered S 4) = false

instance (n i : ℕ) : Decidable (quarticAudit n i) := by unfold quarticAudit; infer_instance

theorem coveredQuarticsLen (S : Finset ℕ) : (covered S 4).length ≤ 70 := by
  have h : quarts.length ≤ 70 := by decide +kernel
  exact (List.length_filter_le ..).trans h

end UnionClosedBoundary.SexticOrbits
