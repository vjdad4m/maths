import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_3_0 : ∀ q ∈ lpWiress0_3_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_1 : ∀ q ∈ lpWiress0_3_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_2 : ∀ q ∈ lpWiress0_3_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_3 : ∀ q ∈ lpWiress0_3_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_4 : ∀ q ∈ lpWiress0_3_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_5 : ∀ q ∈ lpWiress0_3_5, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_6 : ∀ q ∈ lpWiress0_3_6, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_7 : ∀ q ∈ lpWiress0_3_7, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_8 : ∀ q ∈ lpWiress0_3_8, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_9 : ∀ q ∈ lpWiress0_3_9, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_10 : ∀ q ∈ lpWiress0_3_10, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_11 : ∀ q ∈ lpWiress0_3_11, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitChunks0_3_12 : ∀ q ∈ lpWiress0_3_12, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by decide +kernel
private theorem lpOrbitOks0_3_fastSuffixProof11 : ∀ q ∈ lpWiress0_3Suffix11, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_11 lpWiress0_3_12 lpOrbitChunks0_3_11 lpOrbitChunks0_3_12

private theorem lpOrbitOks0_3_fastSuffixProof10 : ∀ q ∈ lpWiress0_3Suffix10, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_10 lpWiress0_3Suffix11 lpOrbitChunks0_3_10 lpOrbitOks0_3_fastSuffixProof11

private theorem lpOrbitOks0_3_fastSuffixProof9 : ∀ q ∈ lpWiress0_3Suffix9, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_9 lpWiress0_3Suffix10 lpOrbitChunks0_3_9 lpOrbitOks0_3_fastSuffixProof10

private theorem lpOrbitOks0_3_fastSuffixProof8 : ∀ q ∈ lpWiress0_3Suffix8, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_8 lpWiress0_3Suffix9 lpOrbitChunks0_3_8 lpOrbitOks0_3_fastSuffixProof9

private theorem lpOrbitOks0_3_fastSuffixProof7 : ∀ q ∈ lpWiress0_3Suffix7, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_7 lpWiress0_3Suffix8 lpOrbitChunks0_3_7 lpOrbitOks0_3_fastSuffixProof8

private theorem lpOrbitOks0_3_fastSuffixProof6 : ∀ q ∈ lpWiress0_3Suffix6, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_6 lpWiress0_3Suffix7 lpOrbitChunks0_3_6 lpOrbitOks0_3_fastSuffixProof7

private theorem lpOrbitOks0_3_fastSuffixProof5 : ∀ q ∈ lpWiress0_3Suffix5, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_5 lpWiress0_3Suffix6 lpOrbitChunks0_3_5 lpOrbitOks0_3_fastSuffixProof6

private theorem lpOrbitOks0_3_fastSuffixProof4 : ∀ q ∈ lpWiress0_3Suffix4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_4 lpWiress0_3Suffix5 lpOrbitChunks0_3_4 lpOrbitOks0_3_fastSuffixProof5

private theorem lpOrbitOks0_3_fastSuffixProof3 : ∀ q ∈ lpWiress0_3Suffix3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_3 lpWiress0_3Suffix4 lpOrbitChunks0_3_3 lpOrbitOks0_3_fastSuffixProof4

private theorem lpOrbitOks0_3_fastSuffixProof2 : ∀ q ∈ lpWiress0_3Suffix2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_2 lpWiress0_3Suffix3 lpOrbitChunks0_3_2 lpOrbitOks0_3_fastSuffixProof3

private theorem lpOrbitOks0_3_fastSuffixProof1 : ∀ q ∈ lpWiress0_3Suffix1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_1 lpWiress0_3Suffix2 lpOrbitChunks0_3_1 lpOrbitOks0_3_fastSuffixProof2

private theorem lpOrbitOks0_3_fastSuffixProof0 : ∀ q ∈ lpWiress0_3Suffix0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q) lpWiress0_3_0 lpWiress0_3Suffix1 lpOrbitChunks0_3_0 lpOrbitOks0_3_fastSuffixProof1

private theorem lpOrbitOks0_3_fast : ∀ q ∈ lpWiress0_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_3 99 q := by
  exact lpOrbitOks0_3_fastSuffixProof0

theorem lpOrbitOks0_3 : ∀ q ∈ lpWiress0_3, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_3 99 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_3 99 q (by decide +kernel) (lpOrbitOks0_3_fast _ h)

end UnionClosedBoundary.FiniteMask
