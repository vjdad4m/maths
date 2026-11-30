import CardinalityElevenDenseFast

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

private def elevenDenseBase {n : ℕ} (p : ℕ × DenseLPRow n) : Option (ℕ × ShapeLPRow n) :=
  match p.2 with
  | .core (.base r) => some (p.1,r)
  | _ => none

private def tripleGuardTerms {n : ℕ} (i j k : Fin n) (w : ℤ) : List (ℕ×ℤ) :=
  ((List.range (2^n)).filter (tripleEscape i j k)).map (fun a => (a,-w)) ++
    [(tripleAnchorMask i j k,w)]

private def tripleCreditTerms {n : ℕ} (i j k : Fin n) (w : ℤ) : List (ℕ×ℤ) :=
  ((List.range (2^n)).filter (tripleDisjoint i j k)).map (fun a => (a,-w*((rank n a-1:ℕ):ℤ))) ++
    [(tripleAnchorMask i j k,3*w)]

private def elevenDenseCutTerms {n : ℕ} (p : ℕ × DenseLPRow n) : List (ℕ×ℤ) :=
  match p.2 with
  | .core (.base _) => []
  | .core (.clique u C) =>
      (C.map fun a => (a,(p.1:ℤ))) ++ [(u,(p.1:ℤ) * (1-(C.length:ℤ)))]
  | .ekr u r C =>
      (C.map fun a => (a,(p.1:ℤ))) ++
      [(u,(p.1:ℤ) * ((((rank n u-1).choose (r-1)):ℤ)-(C.length:ℤ)))]
  | .guard i j k => tripleGuardTerms i j k p.1
  | .credit i j k => tripleCreditTerms i j k p.1
  | .triple i j k => (List.range (2^n)).map (fun a => (a,(p.1:ℤ)*tripleFixedCoeff i j k a))
  | .overlap5 => (List.range (2^n)).map (fun a => (a,(p.1:ℤ)*overlapFiveCoeff a))
  | .overlapBonus => (List.range (2^n)).map (fun a => (a,(p.1:ℤ)*overlapFiveBonusCoeff a))

private def elevenDenseCuts {n : ℕ} (L : DenseLPCombo n) : List (ℕ×ℤ) :=
  L.flatMap elevenDenseCutTerms

private def denseElevenTerm (m : ℕ) (L : DenseLPCombo 11) (a : ℕ) : ℤ :=
  let base := L.filterMap elevenDenseBase
  let t := LPBin.build 11 (sparseCombo base ++ elevenDenseCuts L)
  let T := base.filterMap lpScoreRow
  let total := lpWeightSum T
  if m.testBit a then
    let r := rank10Quick a
    min 0 (t.get 11 a + (2*(r:ℤ)+1)*lpMemberWeight T a - ((r:ℤ)+1)*total)
  else 0

/-- A 128-mask tile of the exact arithmetic lower bound used by the dense checker.
This keeps the integer calculation kernel-checkable when a leaf has many rows. -/
def elevenDenseTile (m : ℕ) (L : DenseLPCombo 11) (tile : ℕ) : ℤ :=
  ∑ a∈range 128,denseElevenTerm m L (tile*128+a)

theorem elevenDenseLower_eq_tiles (m : ℕ) (L : DenseLPCombo 11) :
    elevenDenseLower m L=∑ t∈range 16,elevenDenseTile m L t := by
  change (∑ a∈range (16*128),denseElevenTerm m L a)=_
  exact sum_tiled _ 16 128

#print axioms elevenDenseLower_eq_tiles
end UnionClosedBoundary.FiniteMask
