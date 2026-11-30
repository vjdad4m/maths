import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_5_0 : ∀ q ∈ lpWiress0_5_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_1 : ∀ q ∈ lpWiress0_5_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_2 : ∀ q ∈ lpWiress0_5_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_3 : ∀ q ∈ lpWiress0_5_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_4 : ∀ q ∈ lpWiress0_5_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_5 : ∀ q ∈ lpWiress0_5_5, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_6 : ∀ q ∈ lpWiress0_5_6, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_7 : ∀ q ∈ lpWiress0_5_7, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_8 : ∀ q ∈ lpWiress0_5_8, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_9 : ∀ q ∈ lpWiress0_5_9, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_10 : ∀ q ∈ lpWiress0_5_10, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_11 : ∀ q ∈ lpWiress0_5_11, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitChunks0_5_12 : ∀ q ∈ lpWiress0_5_12, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by decide +kernel
private theorem lpOrbitOks0_5_fastSuffixProof11 : ∀ q ∈ lpWiress0_5Suffix11, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_11 lpWiress0_5_12 lpOrbitChunks0_5_11 lpOrbitChunks0_5_12

private theorem lpOrbitOks0_5_fastSuffixProof10 : ∀ q ∈ lpWiress0_5Suffix10, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_10 lpWiress0_5Suffix11 lpOrbitChunks0_5_10 lpOrbitOks0_5_fastSuffixProof11

private theorem lpOrbitOks0_5_fastSuffixProof9 : ∀ q ∈ lpWiress0_5Suffix9, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_9 lpWiress0_5Suffix10 lpOrbitChunks0_5_9 lpOrbitOks0_5_fastSuffixProof10

private theorem lpOrbitOks0_5_fastSuffixProof8 : ∀ q ∈ lpWiress0_5Suffix8, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_8 lpWiress0_5Suffix9 lpOrbitChunks0_5_8 lpOrbitOks0_5_fastSuffixProof9

private theorem lpOrbitOks0_5_fastSuffixProof7 : ∀ q ∈ lpWiress0_5Suffix7, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_7 lpWiress0_5Suffix8 lpOrbitChunks0_5_7 lpOrbitOks0_5_fastSuffixProof8

private theorem lpOrbitOks0_5_fastSuffixProof6 : ∀ q ∈ lpWiress0_5Suffix6, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_6 lpWiress0_5Suffix7 lpOrbitChunks0_5_6 lpOrbitOks0_5_fastSuffixProof7

private theorem lpOrbitOks0_5_fastSuffixProof5 : ∀ q ∈ lpWiress0_5Suffix5, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_5 lpWiress0_5Suffix6 lpOrbitChunks0_5_5 lpOrbitOks0_5_fastSuffixProof6

private theorem lpOrbitOks0_5_fastSuffixProof4 : ∀ q ∈ lpWiress0_5Suffix4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_4 lpWiress0_5Suffix5 lpOrbitChunks0_5_4 lpOrbitOks0_5_fastSuffixProof5

private theorem lpOrbitOks0_5_fastSuffixProof3 : ∀ q ∈ lpWiress0_5Suffix3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_3 lpWiress0_5Suffix4 lpOrbitChunks0_5_3 lpOrbitOks0_5_fastSuffixProof4

private theorem lpOrbitOks0_5_fastSuffixProof2 : ∀ q ∈ lpWiress0_5Suffix2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_2 lpWiress0_5Suffix3 lpOrbitChunks0_5_2 lpOrbitOks0_5_fastSuffixProof3

private theorem lpOrbitOks0_5_fastSuffixProof1 : ∀ q ∈ lpWiress0_5Suffix1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_1 lpWiress0_5Suffix2 lpOrbitChunks0_5_1 lpOrbitOks0_5_fastSuffixProof2

private theorem lpOrbitOks0_5_fastSuffixProof0 : ∀ q ∈ lpWiress0_5Suffix0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q) lpWiress0_5_0 lpWiress0_5Suffix1 lpOrbitChunks0_5_0 lpOrbitOks0_5_fastSuffixProof1

private theorem lpOrbitOks0_5_fast : ∀ q ∈ lpWiress0_5, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_5 103 q := by
  exact lpOrbitOks0_5_fastSuffixProof0

theorem lpOrbitOks0_5 : ∀ q ∈ lpWiress0_5, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_5 103 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_5 103 q (by decide +kernel) (lpOrbitOks0_5_fast _ h)

end UnionClosedBoundary.FiniteMask
