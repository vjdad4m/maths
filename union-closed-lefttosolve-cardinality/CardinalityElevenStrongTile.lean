import CardinalityElevenStrongFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 35000
set_option maxHeartbeats 15000000

private theorem sum_shift_range (f : ℕ → ℤ) (m n : ℕ) :
    (∑ i∈range (m+n),f i)=(∑ i∈range m,f i)+∑ i∈range n,f (m+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,sum_range_succ,sum_range_succ (f := fun i => f (m+i)),ih]
    omega

private theorem sum_tiled (f : ℕ → ℤ) (count width : ℕ) :
    (∑ i∈range (count*width),f i)=
      ∑ t∈range count,∑ i∈range width,f (t*width+i) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_shift_range,ih,sum_range_succ]

private def tileBase {n : ℕ} (p : ℕ × StrongLPRow n) : Option (ℕ × ShapeLPRow n) :=
  match p.2 with
  | .base r => some (p.1,r)
  | _ => none

private def tileCutTerms {n : ℕ} (p : ℕ × StrongLPRow n) : List (ℕ×ℤ) :=
  match p.2 with
  | .base _ => []
  | .clique u C =>
      (C.map fun a => (a,(p.1:ℤ))) ++ [(u,(p.1:ℤ) * (1-(C.length:ℤ)))]

private def strongElevenTerm (m : ℕ) (L : StrongLPCombo 11) (a : ℕ) : ℤ :=
  let base := L.filterMap tileBase
  let t := LPBin.build 11 (sparseCombo base ++ L.flatMap tileCutTerms)
  let T := base.filterMap lpScoreRow
  let total := lpWeightSum T
  if m.testBit a then
    let r := rank10Quick a
    min 0 (t.get 11 a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*total)
  else 0

/-- One eighth of the exact eleven-bit arithmetic lower bound. -/
def elevenStrongTile (m : ℕ) (L : StrongLPCombo 11) (tile : ℕ) : ℤ :=
  ∑ a∈range 256,strongElevenTerm m L (tile*256+a)

theorem elevenStrongLower_eq_tiles (m : ℕ) (L : StrongLPCombo 11) :
    elevenStrongLower m L=∑ t∈range 8,elevenStrongTile m L t := by
  change (∑ a∈range (8*256),strongElevenTerm m L a)=_
  exact sum_tiled _ 8 256

#print axioms elevenStrongLower_eq_tiles
end UnionClosedBoundary.FiniteMask
