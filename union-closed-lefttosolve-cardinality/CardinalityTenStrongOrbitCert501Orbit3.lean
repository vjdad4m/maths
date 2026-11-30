import CardinalityTenStrongOrbitCert501Data
import CardinalityTenOrbitRankFrame
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

private def lpAssumes501_3_except_rank5 : List (ℕ×Bool) := [(15,true)]
private theorem lpAssumes501_3_rank5_frame :
    orbitFixedPacked lpAssumes501_3 = orbitFixedPacked (lpAssumes501_3_except_rank5 ++ rankAbsent 10 5) := by decide +kernel
private theorem lpAssumes501_3_bounds : ∀ b∈lpAssumes501_3, b.1<2^10 := by decide +kernel

private theorem lpOrbitChunks501_3_0 : ∀ q ∈ lpWiress501_3_0, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q := by decide +kernel
private theorem lpOrbitChunks501_3_1 : ∀ q ∈ lpWiress501_3_1, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q := by decide +kernel
private theorem lpOrbitChunks501_3_2 : ∀ q ∈ lpWiress501_3_2, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q := by decide +kernel
private theorem lpOrbitChunks501_3_3 : ∀ q ∈ lpWiress501_3_3, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q := by decide +kernel
private theorem lpOrbitChunks501_3_4 : ∀ q ∈ lpWiress501_3_4, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q := by decide +kernel
private theorem lpOrbitChunks501_3_5 : ∀ q ∈ lpWiress501_3_5, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q := by decide +kernel
private theorem lpOrbitChunks501_3_6 : ∀ q ∈ lpWiress501_3_6, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q := by decide +kernel
private theorem lpOrbitChunks501_3_7 : ∀ q ∈ lpWiress501_3_7, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q := by decide +kernel
private theorem lpOrbitOks501_3_fastSuffixProof6 : ∀ q ∈ lpWiress501_3Suffix6, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q) lpWiress501_3_6 lpWiress501_3_7 lpOrbitChunks501_3_6 lpOrbitChunks501_3_7

private theorem lpOrbitOks501_3_fastSuffixProof5 : ∀ q ∈ lpWiress501_3Suffix5, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q) lpWiress501_3_5 lpWiress501_3Suffix6 lpOrbitChunks501_3_5 lpOrbitOks501_3_fastSuffixProof6

private theorem lpOrbitOks501_3_fastSuffixProof4 : ∀ q ∈ lpWiress501_3Suffix4, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q) lpWiress501_3_4 lpWiress501_3Suffix5 lpOrbitChunks501_3_4 lpOrbitOks501_3_fastSuffixProof5

private theorem lpOrbitOks501_3_fastSuffixProof3 : ∀ q ∈ lpWiress501_3Suffix3, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q) lpWiress501_3_3 lpWiress501_3Suffix4 lpOrbitChunks501_3_3 lpOrbitOks501_3_fastSuffixProof4

private theorem lpOrbitOks501_3_fastSuffixProof2 : ∀ q ∈ lpWiress501_3Suffix2, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q) lpWiress501_3_2 lpWiress501_3Suffix3 lpOrbitChunks501_3_2 lpOrbitOks501_3_fastSuffixProof3

private theorem lpOrbitOks501_3_fastSuffixProof1 : ∀ q ∈ lpWiress501_3Suffix1, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q) lpWiress501_3_1 lpWiress501_3Suffix2 lpOrbitChunks501_3_1 lpOrbitOks501_3_fastSuffixProof2

private theorem lpOrbitOks501_3_fastSuffixProof0 : ∀ q ∈ lpWiress501_3Suffix0, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q) lpWiress501_3_0 lpWiress501_3Suffix1 lpOrbitChunks501_3_0 lpOrbitOks501_3_fastSuffixProof1

private theorem lpOrbitOks501_3_fast : ∀ q ∈ lpWiress501_3, orbitChoiceFast tenStrongOrbitShape501 lpAssumes501_3_except_rank5 49 q := by
  exact lpOrbitOks501_3_fastSuffixProof0

theorem lpOrbitOks501_3 : ∀ q ∈ lpWiress501_3, orbitChoiceValid tenStrongOrbitShape501 lpAssumes501_3 49 q := by
  intro q h
  exact orbitChoiceRankFrame_sound tenStrongOrbitShape501 lpAssumes501_3 lpAssumes501_3_except_rank5 49 5 q lpAssumes501_3_bounds lpAssumes501_3_rank5_frame (lpOrbitOks501_3_fast _ h)

end UnionClosedBoundary.FiniteMask
