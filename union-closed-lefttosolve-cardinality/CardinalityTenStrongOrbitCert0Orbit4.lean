import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck
import CardinalityTenOrbitAppend

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 20000000
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_4_0 : ∀ q ∈ lpWiress0_4_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_1 : ∀ q ∈ lpWiress0_4_1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_2 : ∀ q ∈ lpWiress0_4_2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_3 : ∀ q ∈ lpWiress0_4_3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_4 : ∀ q ∈ lpWiress0_4_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_5 : ∀ q ∈ lpWiress0_4_5, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_6 : ∀ q ∈ lpWiress0_4_6, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_7 : ∀ q ∈ lpWiress0_4_7, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_8 : ∀ q ∈ lpWiress0_4_8, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_9 : ∀ q ∈ lpWiress0_4_9, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_10 : ∀ q ∈ lpWiress0_4_10, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_11 : ∀ q ∈ lpWiress0_4_11, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitChunks0_4_12 : ∀ q ∈ lpWiress0_4_12, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by decide +kernel
private theorem lpOrbitOks0_4_fastSuffixProof11 : ∀ q ∈ lpWiress0_4Suffix11, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_11 lpWiress0_4_12 lpOrbitChunks0_4_11 lpOrbitChunks0_4_12

private theorem lpOrbitOks0_4_fastSuffixProof10 : ∀ q ∈ lpWiress0_4Suffix10, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_10 lpWiress0_4Suffix11 lpOrbitChunks0_4_10 lpOrbitOks0_4_fastSuffixProof11

private theorem lpOrbitOks0_4_fastSuffixProof9 : ∀ q ∈ lpWiress0_4Suffix9, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_9 lpWiress0_4Suffix10 lpOrbitChunks0_4_9 lpOrbitOks0_4_fastSuffixProof10

private theorem lpOrbitOks0_4_fastSuffixProof8 : ∀ q ∈ lpWiress0_4Suffix8, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_8 lpWiress0_4Suffix9 lpOrbitChunks0_4_8 lpOrbitOks0_4_fastSuffixProof9

private theorem lpOrbitOks0_4_fastSuffixProof7 : ∀ q ∈ lpWiress0_4Suffix7, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_7 lpWiress0_4Suffix8 lpOrbitChunks0_4_7 lpOrbitOks0_4_fastSuffixProof8

private theorem lpOrbitOks0_4_fastSuffixProof6 : ∀ q ∈ lpWiress0_4Suffix6, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_6 lpWiress0_4Suffix7 lpOrbitChunks0_4_6 lpOrbitOks0_4_fastSuffixProof7

private theorem lpOrbitOks0_4_fastSuffixProof5 : ∀ q ∈ lpWiress0_4Suffix5, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_5 lpWiress0_4Suffix6 lpOrbitChunks0_4_5 lpOrbitOks0_4_fastSuffixProof6

private theorem lpOrbitOks0_4_fastSuffixProof4 : ∀ q ∈ lpWiress0_4Suffix4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_4 lpWiress0_4Suffix5 lpOrbitChunks0_4_4 lpOrbitOks0_4_fastSuffixProof5

private theorem lpOrbitOks0_4_fastSuffixProof3 : ∀ q ∈ lpWiress0_4Suffix3, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_3 lpWiress0_4Suffix4 lpOrbitChunks0_4_3 lpOrbitOks0_4_fastSuffixProof4

private theorem lpOrbitOks0_4_fastSuffixProof2 : ∀ q ∈ lpWiress0_4Suffix2, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_2 lpWiress0_4Suffix3 lpOrbitChunks0_4_2 lpOrbitOks0_4_fastSuffixProof3

private theorem lpOrbitOks0_4_fastSuffixProof1 : ∀ q ∈ lpWiress0_4Suffix1, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_1 lpWiress0_4Suffix2 lpOrbitChunks0_4_1 lpOrbitOks0_4_fastSuffixProof2

private theorem lpOrbitOks0_4_fastSuffixProof0 : ∀ q ∈ lpWiress0_4Suffix0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q :=
  @orbitCoverage_append (ℕ × MaskRewire 10) (fun q => orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q) lpWiress0_4_0 lpWiress0_4Suffix1 lpOrbitChunks0_4_0 lpOrbitOks0_4_fastSuffixProof1

private theorem lpOrbitOks0_4_fast : ∀ q ∈ lpWiress0_4, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_4 227 q := by
  exact lpOrbitOks0_4_fastSuffixProof0

theorem lpOrbitOks0_4 : ∀ q ∈ lpWiress0_4, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_4 227 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_4 227 q (by decide +kernel) (lpOrbitOks0_4_fast _ h)

end UnionClosedBoundary.FiniteMask
