import DagColoredBalanced
import DagMixedBalancedReconstruction

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagBiSeparated
open DagBalanced DagMixedBalance DagColoredDegree DagColoredDigraph

namespace DagColoredDigraph
set_option maxHeartbeats 2000000

/-- A directed square with opposite vertices paired reciprocally; each
square vertex also has a private reciprocal leaf. -/
def mixedSquare (a b : Fin 8) : Bool :=
  decide ((a.val<4 ∧ b.val<4 ∧ ((a.val+1)%4=b.val ∨ (a.val+2)%4=b.val)) ∨
      a.val+4=b.val ∨ b.val+4=a.val)

theorem square_loopless : Loopless mixedSquare := by
  change ∀ a : Fin 8,mixedSquare a a=false
  decide

theorem square_balanced : Balanced mixedSquare := by
  apply balance_vec.mpr
  decide

theorem square_sparse : Sparse mixedSquare := by
  change ∀ a : Fin 8,outdeg (weak mixedSquare) a<7
  decide

theorem square_separated : ReciprocalStrataSeparated mixedSquare := by
  change ∀ a b : Fin 8,vec (tag mixedSquare) univ a 0=vec (tag mixedSquare) univ b 0 →
    vec (tag mixedSquare) univ a 2+1≠vec (tag mixedSquare) univ b 2
  decide

theorem square_not_previous_sufficient_classes :
    (∀ a,outdeg (recip mixedSquare) a≠0) ∧
    outdeg (recip mixedSquare) (4 : Fin 8)=1 ∧
    ∀ a,¬SafeIncoming (recip mixedSquare) a := by
  refine ⟨by decide,by decide,?_⟩
  intro a
  have e : ∀ p : Fin 8,∃ b c : Fin 8,recip mixedSquare b p=true ∧
      recip mixedSquare c p=false ∧
      outdeg (recip mixedSquare) c+1=outdeg (recip mixedSquare) b := by decide
  obtain ⟨b,c,hb,hc,h⟩ := e a
  exact fun s=>s b c hb hc h

theorem square_reconstruct {H : Graph 8} (d : SameDeck mixedSquare H) : Iso mixedSquare H :=
  reconstruct_balanced_strata (by decide : 4≤7) d square_loopless square_sparse square_balanced square_separated

#print axioms square_reconstruct
#print axioms square_not_previous_sufficient_classes
end DagColoredDigraph
