import SingleEdgePlanar

namespace MaximumMatchingAugment.SingleEdgeConsequences
open SimpleGraph MatchingTotal BookTail

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem row5221 {M : Family V} (m : MaxMatching (edges G) M) (small : M.card≤1) :
    BookTail.Chordal G ∧ G.CliqueFree 4 :=
  ⟨SingleEdgeMaximalStructure.row5220 G m small,SingleEdgeMaximalStructure.row5219 G m small⟩

theorem row5222 {M : Family V} (m : MaxMatching (edges G) M) (small : M.card≤1) :
    BookTail.Chordal G ∧ BookTail.Planar G :=
  ⟨SingleEdgeMaximalStructure.row5220 G m small,SingleEdgePlanar.row5223 G m small⟩

theorem row5224 {M : Family V} (m : MaxMatching (edges G) M) (small : M.card≤1) :
    BookTail.Planar G ∧ G.CliqueFree 4 :=
  ⟨SingleEdgePlanar.row5223 G m small,SingleEdgeMaximalStructure.row5219 G m small⟩

#print axioms row5221
#print axioms row5222
#print axioms row5224
end MaximumMatchingAugment.SingleEdgeConsequences
