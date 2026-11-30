import CardinalityNineSevenBlocks
import CardinalityPairedCliqueSearch

namespace UnionClosedBoundary.NineMask

def sevens (k : ℕ) : List ℕ := (List.range k).map nineSeven

def sevenGood (k a : ℕ) : Bool := (sevens k).all (fun d => a ||| d == d || a ||| d == 511)

def rankBoard (k r : ℕ) : List ℕ :=
  (List.range 512).filter (fun a => width a == r && sevenGood k a)

def sixGood (k d a : ℕ) : Bool :=
  let u := a ||| d
  u == d || u == 511 || (sevens k).contains u

def rankBoardAtSix (k d r : ℕ) : List ℕ :=
  (rankBoard k r).filter (sixGood k d)

def joinGood (k : ℕ) (s : List ℕ) (a b : ℕ) : Bool :=
  let u := a ||| b
  decide (width u ≤ 5) || s.contains u || (sevens k).contains u || u == 511

theorem four_sevens_count :
    (rankBoard 4 3).length ≤ 4 ∧ (rankBoard 4 4).length ≤ 6 := by decide +kernel

theorem three_sevens_rank_counts :
    (rankBoard 3 3).length ≤ 64 ∧ (rankBoard 3 4).length ≤ 12 := by decide +kernel

theorem noSixThreeSevens :
    searchPairedClique (joinGood 3 []) 64 5 (rankBoard 3 3) = false := by decide +kernel

def threeWithSix (d : ℕ) : Prop :=
  (rankBoardAtSix 3 d 3).length ≤ 8 ∧ (rankBoardAtSix 3 d 4).length ≤ 9 ∧
    searchPairedClique (joinGood 3 [d]) 64 8 (rankBoardAtSix 3 d 3) = false

instance (d : ℕ) : Decidable (threeWithSix d) := by unfold threeWithSix; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem three_sevens_sextic_board : ∀ d ∈ rankBoard 3 6, threeWithSix d := by decide +kernel

#print axioms three_sevens_sextic_board
end UnionClosedBoundary.NineMask
