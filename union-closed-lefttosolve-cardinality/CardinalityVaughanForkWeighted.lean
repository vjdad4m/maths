import CardinalityVaughanForkMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanForkWeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanForkWeights (decodeSubset 6 a)

private def vaughanForkWeightedLeaf0Yes : Finset ℕ := {63,2}
private def vaughanForkWeightedLeaf0No : Finset ℕ := ∅
private def vaughanForkWeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 37,128),(.stable 0 61,120),(.stable 1 61,173),(.stable 2 38,128),
  (.stable 2 39,560),(.stable 2 56,677),(.stable 2 62,800),(.upper 6,148),
  (.stable 8 37,408),(.stable 9 38,282),(.stable 10 37,424),(.stable 11 37,264),
  (.stable 12 56,128),(.stable 14 38,159),(.stable 16 37,5),(.stable 16 38,403),
  (.stable 17 38,166),(.stable 18 37,424),(.stable 20 38,13),(.stable 20 39,227),
  (.stable 22 37,159),(.upper 24,308),(.stable 28 56,144),(.stable 32 61,228),
  (.stable 40 37,27),(.stable 43 56,80),(.stable 46 37,6),(.stable 48 37,299),
  (.join 1 4,114),(.join 1 50,89),(.join 2 13,159),(.join 2 24,12),
  (.join 2 41,89),(.join 2 49,89),(.join 3 28,49),(.join 3 33,23),
  (.join 3 40,272),(.join 4 19,191),(.join 4 25,26),(.join 5 26,182),
  (.join 5 56,201),(.join 6 9,32),(.join 6 42,89),(.join 7 24,47),
  (.join 8 36,16),(.join 9 58,110),(.join 12 26,47),(.join 12 34,174),
  (.join 16 36,16),(.join 17 34,30),(.join 17 36,112),(.join 17 58,116),
  (.join 19 32,73),(.join 20 25,21),(.join 20 27,88),(.join 21 26,159),
  (.join 24 33,137),(.join 25 34,15),(.join 25 58,314),(.join 28 33,59),
  (.join 28 45,19),(.present 2,2138),(.present 63,1488)}

private theorem vaughanForkWeightedLeaf0Valid :
    ∀ e∈vaughanForkWeightedLeaf0Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkWeightedLeaf0Yes vaughanForkWeightedLeaf0No e.1=true := by decide
private theorem vaughanForkWeightedLeaf0Offset : maskCertificateOffset vaughanForkWeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanForkWeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkWeightedLeaf0Rows a=(1:ℤ)*vaughanForkWeightedMaskScore a := by decide

private def vaughanForkWeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanForkWeightedLeaf1No : Finset ℕ := {2}
private def vaughanForkWeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 37,256),(.stable 0 38,240),(.stable 1 38,285),(.stable 1 61,467),
  (.stable 3 56,688),(.stable 4 38,16),(.stable 4 61,479),(.stable 8 37,816),
  (.stable 9 38,848),(.stable 10 37,228),(.stable 10 38,250),(.stable 10 62,56),
  (.stable 11 56,465),(.stable 12 39,698),(.stable 16 37,234),(.stable 16 38,582),
  (.stable 17 38,464),(.stable 18 37,574),(.stable 18 56,274),(.stable 19 37,295),
  (.stable 19 56,117),(.stable 20 38,250),(.stable 20 39,446),(.stable 20 56,2),
  (.stable 21 38,173),(.lower 23,130),(.stable 24 37,430),(.stable 24 38,578),
  (.stable 25 56,69),(.stable 26 38,564),(.stable 28 56,542),(.stable 32 39,602),
  (.stable 33 38,233),(.stable 33 56,205),(.lower 35,46),(.stable 36 61,224),
  (.stable 40 37,16),(.stable 40 38,582),(.stable 42 37,178),(.lower 43,330),
  (.stable 48 37,598),(.stable 56 38,402),(.join 4 25,94),(.join 4 26,73),
  (.join 5 14,246),(.join 5 19,116),(.join 5 27,176),(.join 6 25,517),
  (.join 6 26,21),(.join 7 26,94),(.join 8 36,32),(.join 10 13,136),
  (.join 10 41,178),(.join 11 21,9),(.join 11 34,54),(.join 13 22,182),
  (.join 14 25,72),(.join 16 36,32),(.join 17 34,384),(.join 21 22,136),
  (.join 49 50,178),(.present 63,2976),(.absent 2,752)}

private theorem vaughanForkWeightedLeaf1Valid :
    ∀ e∈vaughanForkWeightedLeaf1Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkWeightedLeaf1Yes vaughanForkWeightedLeaf1No e.1=true := by decide
private theorem vaughanForkWeightedLeaf1Offset : maskCertificateOffset vaughanForkWeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanForkWeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkWeightedLeaf1Rows a=(2:ℤ)*vaughanForkWeightedMaskScore a := by decide

theorem vaughanForkWeighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanForkMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanForkWeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanFork_full_move
    rw [vaughanFork_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 2∈S
  · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkWeightedLeaf0Yes vaughanForkWeightedLeaf0No
      vaughanForkWeightedMaskScore vaughanForkWeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanForkWeightedLeaf0Valid (by decide) vaughanForkWeightedLeaf0Offset vaughanForkWeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanForkWeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanForkWeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkWeightedLeaf1Yes vaughanForkWeightedLeaf1No
      vaughanForkWeightedMaskScore vaughanForkWeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanForkWeightedLeaf1Valid (by decide) vaughanForkWeightedLeaf1Offset vaughanForkWeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanForkWeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanForkWeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanForkWeighted_mask_law
end UnionClosedBoundary
