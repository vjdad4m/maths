import DagEightTreeSound
import DagEightTreeParents
import DagEightTreeOrientations

open DagPathSquare DagArcCount Finset

namespace DagEightTree
theorem reconstruct_eight_seven {G H : Graph 8} (deck : SameDeck G H)
    (wf : WellFounded (fun a b=>G a b=true)) (cnt : arcCount G univ=7) : Iso G H :=
  reconstruct_with_data checked_parents treeLookup checked_orientations deck wf cnt

#print axioms reconstruct_eight_seven
end DagEightTree
