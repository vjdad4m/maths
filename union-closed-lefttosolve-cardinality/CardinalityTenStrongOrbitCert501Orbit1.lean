import CardinalityTenStrongOrbitCert501Data
import CardinalityTenOrbitRankFrame
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

private def lpAssumes501_1_except_rank5 : List (ℕ×Bool) := []
private theorem lpAssumes501_1_rank5_frame :
    orbitFixedPacked lpAssumes501_1 = orbitFixedPacked (lpAssumes501_1_except_rank5 ++ rankAbsent 10 5) := by decide +kernel
private theorem lpAssumes501_1_bounds : ∀ b∈lpAssumes501_1, b.1<2^10 := by decide +kernel

private theorem lpOrbitChunks501_1_0 : ∀ q ∈ lpWiress501_1_0, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_1 : ∀ q ∈ lpWiress501_1_1, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_2 : ∀ q ∈ lpWiress501_1_2, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_3 : ∀ q ∈ lpWiress501_1_3, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_4 : ∀ q ∈ lpWiress501_1_4, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_5 : ∀ q ∈ lpWiress501_1_5, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_6 : ∀ q ∈ lpWiress501_1_6, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_7 : ∀ q ∈ lpWiress501_1_7, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_8 : ∀ q ∈ lpWiress501_1_8, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_9 : ∀ q ∈ lpWiress501_1_9, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_10 : ∀ q ∈ lpWiress501_1_10, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_11 : ∀ q ∈ lpWiress501_1_11, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_12 : ∀ q ∈ lpWiress501_1_12, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_13 : ∀ q ∈ lpWiress501_1_13, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_14 : ∀ q ∈ lpWiress501_1_14, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_15 : ∀ q ∈ lpWiress501_1_15, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_16 : ∀ q ∈ lpWiress501_1_16, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_17 : ∀ q ∈ lpWiress501_1_17, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_18 : ∀ q ∈ lpWiress501_1_18, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_19 : ∀ q ∈ lpWiress501_1_19, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_20 : ∀ q ∈ lpWiress501_1_20, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_21 : ∀ q ∈ lpWiress501_1_21, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_22 : ∀ q ∈ lpWiress501_1_22, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_23 : ∀ q ∈ lpWiress501_1_23, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_24 : ∀ q ∈ lpWiress501_1_24, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_25 : ∀ q ∈ lpWiress501_1_25, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitChunks501_1_26 : ∀ q ∈ lpWiress501_1_26, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by decide +kernel
private theorem lpOrbitOks501_1_fastSuffixProof25 : ∀ q ∈ lpWiress501_1Suffix25, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_25 lpWiress501_1_26 lpOrbitChunks501_1_25 lpOrbitChunks501_1_26

private theorem lpOrbitOks501_1_fastSuffixProof24 : ∀ q ∈ lpWiress501_1Suffix24, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_24 lpWiress501_1Suffix25 lpOrbitChunks501_1_24 lpOrbitOks501_1_fastSuffixProof25

private theorem lpOrbitOks501_1_fastSuffixProof23 : ∀ q ∈ lpWiress501_1Suffix23, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_23 lpWiress501_1Suffix24 lpOrbitChunks501_1_23 lpOrbitOks501_1_fastSuffixProof24

private theorem lpOrbitOks501_1_fastSuffixProof22 : ∀ q ∈ lpWiress501_1Suffix22, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_22 lpWiress501_1Suffix23 lpOrbitChunks501_1_22 lpOrbitOks501_1_fastSuffixProof23

private theorem lpOrbitOks501_1_fastSuffixProof21 : ∀ q ∈ lpWiress501_1Suffix21, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_21 lpWiress501_1Suffix22 lpOrbitChunks501_1_21 lpOrbitOks501_1_fastSuffixProof22

private theorem lpOrbitOks501_1_fastSuffixProof20 : ∀ q ∈ lpWiress501_1Suffix20, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_20 lpWiress501_1Suffix21 lpOrbitChunks501_1_20 lpOrbitOks501_1_fastSuffixProof21

private theorem lpOrbitOks501_1_fastSuffixProof19 : ∀ q ∈ lpWiress501_1Suffix19, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_19 lpWiress501_1Suffix20 lpOrbitChunks501_1_19 lpOrbitOks501_1_fastSuffixProof20

private theorem lpOrbitOks501_1_fastSuffixProof18 : ∀ q ∈ lpWiress501_1Suffix18, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_18 lpWiress501_1Suffix19 lpOrbitChunks501_1_18 lpOrbitOks501_1_fastSuffixProof19

private theorem lpOrbitOks501_1_fastSuffixProof17 : ∀ q ∈ lpWiress501_1Suffix17, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_17 lpWiress501_1Suffix18 lpOrbitChunks501_1_17 lpOrbitOks501_1_fastSuffixProof18

private theorem lpOrbitOks501_1_fastSuffixProof16 : ∀ q ∈ lpWiress501_1Suffix16, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_16 lpWiress501_1Suffix17 lpOrbitChunks501_1_16 lpOrbitOks501_1_fastSuffixProof17

private theorem lpOrbitOks501_1_fastSuffixProof15 : ∀ q ∈ lpWiress501_1Suffix15, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_15 lpWiress501_1Suffix16 lpOrbitChunks501_1_15 lpOrbitOks501_1_fastSuffixProof16

private theorem lpOrbitOks501_1_fastSuffixProof14 : ∀ q ∈ lpWiress501_1Suffix14, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_14 lpWiress501_1Suffix15 lpOrbitChunks501_1_14 lpOrbitOks501_1_fastSuffixProof15

private theorem lpOrbitOks501_1_fastSuffixProof13 : ∀ q ∈ lpWiress501_1Suffix13, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_13 lpWiress501_1Suffix14 lpOrbitChunks501_1_13 lpOrbitOks501_1_fastSuffixProof14

private theorem lpOrbitOks501_1_fastSuffixProof12 : ∀ q ∈ lpWiress501_1Suffix12, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_12 lpWiress501_1Suffix13 lpOrbitChunks501_1_12 lpOrbitOks501_1_fastSuffixProof13

private theorem lpOrbitOks501_1_fastSuffixProof11 : ∀ q ∈ lpWiress501_1Suffix11, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_11 lpWiress501_1Suffix12 lpOrbitChunks501_1_11 lpOrbitOks501_1_fastSuffixProof12

private theorem lpOrbitOks501_1_fastSuffixProof10 : ∀ q ∈ lpWiress501_1Suffix10, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_10 lpWiress501_1Suffix11 lpOrbitChunks501_1_10 lpOrbitOks501_1_fastSuffixProof11

private theorem lpOrbitOks501_1_fastSuffixProof9 : ∀ q ∈ lpWiress501_1Suffix9, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_9 lpWiress501_1Suffix10 lpOrbitChunks501_1_9 lpOrbitOks501_1_fastSuffixProof10

private theorem lpOrbitOks501_1_fastSuffixProof8 : ∀ q ∈ lpWiress501_1Suffix8, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_8 lpWiress501_1Suffix9 lpOrbitChunks501_1_8 lpOrbitOks501_1_fastSuffixProof9

private theorem lpOrbitOks501_1_fastSuffixProof7 : ∀ q ∈ lpWiress501_1Suffix7, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_7 lpWiress501_1Suffix8 lpOrbitChunks501_1_7 lpOrbitOks501_1_fastSuffixProof8

private theorem lpOrbitOks501_1_fastSuffixProof6 : ∀ q ∈ lpWiress501_1Suffix6, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_6 lpWiress501_1Suffix7 lpOrbitChunks501_1_6 lpOrbitOks501_1_fastSuffixProof7

private theorem lpOrbitOks501_1_fastSuffixProof5 : ∀ q ∈ lpWiress501_1Suffix5, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_5 lpWiress501_1Suffix6 lpOrbitChunks501_1_5 lpOrbitOks501_1_fastSuffixProof6

private theorem lpOrbitOks501_1_fastSuffixProof4 : ∀ q ∈ lpWiress501_1Suffix4, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_4 lpWiress501_1Suffix5 lpOrbitChunks501_1_4 lpOrbitOks501_1_fastSuffixProof5

private theorem lpOrbitOks501_1_fastSuffixProof3 : ∀ q ∈ lpWiress501_1Suffix3, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_3 lpWiress501_1Suffix4 lpOrbitChunks501_1_3 lpOrbitOks501_1_fastSuffixProof4

private theorem lpOrbitOks501_1_fastSuffixProof2 : ∀ q ∈ lpWiress501_1Suffix2, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_2 lpWiress501_1Suffix3 lpOrbitChunks501_1_2 lpOrbitOks501_1_fastSuffixProof3

private theorem lpOrbitOks501_1_fastSuffixProof1 : ∀ q ∈ lpWiress501_1Suffix1, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_1 lpWiress501_1Suffix2 lpOrbitChunks501_1_1 lpOrbitOks501_1_fastSuffixProof2

private theorem lpOrbitOks501_1_fastSuffixProof0 : ∀ q ∈ lpWiress501_1Suffix0, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q) lpWiress501_1_0 lpWiress501_1Suffix1 lpOrbitChunks501_1_0 lpOrbitOks501_1_fastSuffixProof1

private theorem lpOrbitOks501_1_fast : ∀ q ∈ lpWiress501_1, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_1_except_rank5 15 q := by
  exact lpOrbitOks501_1_fastSuffixProof0

theorem lpOrbitOks501_1 : ∀ q ∈ lpWiress501_1, orbitChoiceValid tenStrongOrbitShape501 lpAssumes501_1 15 q := by
  intro q h
  exact orbitChoiceRankFrame_sound tenStrongOrbitShape501 lpAssumes501_1 lpAssumes501_1_except_rank5 15 5 q lpAssumes501_1_bounds lpAssumes501_1_rank5_frame (lpOrbitOks501_1_fast _ h)

end UnionClosedBoundary.FiniteMask
