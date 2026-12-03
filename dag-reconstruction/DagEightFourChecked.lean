import DagEightFourPivot00
import DagEightFourPivot01
import DagEightFourPivot02
import DagEightFourPivot03
import DagEightFourPivot04
import DagEightFourPivot05
import DagEightFourPivot06
import DagEightFourPivot07
import DagEightFourPivot08
import DagEightFourPivot09
import DagEightFourPivot10
import DagEightFourPivot11
import DagEightFourPivot12
import DagEightFourPivot13
import DagEightFourPivot14
import DagEightFourPivot15
import DagEightFourPivot16
import DagEightFourPivot17
import DagEightFourPivot18
import DagEightFourPivot19
import DagEightFourPivot20
import DagEightFourPivot21
import DagEightFourPivot22
import DagEightFourPivot23
import DagEightFourPivot24

namespace DagEightFour
set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem allFourReplay (a b c d : Fin 28) (ab : a<b) (bc : b<c) (cd : c<d) :
    ∃ w,PackedValid decoder a b c d w := by
  fin_cases a
  · exact pivot00 b c d ab bc cd
  · exact pivot01 b c d ab bc cd
  · exact pivot02 b c d ab bc cd
  · exact pivot03 b c d ab bc cd
  · exact pivot04 b c d ab bc cd
  · exact pivot05 b c d ab bc cd
  · exact pivot06 b c d ab bc cd
  · exact pivot07 b c d ab bc cd
  · exact pivot08 b c d ab bc cd
  · exact pivot09 b c d ab bc cd
  · exact pivot10 b c d ab bc cd
  · exact pivot11 b c d ab bc cd
  · exact pivot12 b c d ab bc cd
  · exact pivot13 b c d ab bc cd
  · exact pivot14 b c d ab bc cd
  · exact pivot15 b c d ab bc cd
  · exact pivot16 b c d ab bc cd
  · exact pivot17 b c d ab bc cd
  · exact pivot18 b c d ab bc cd
  · exact pivot19 b c d ab bc cd
  · exact pivot20 b c d ab bc cd
  · exact pivot21 b c d ab bc cd
  · exact pivot22 b c d ab bc cd
  · exact pivot23 b c d ab bc cd
  · exact pivot24 b c d ab bc cd
  · have h₁ : 25<b.val := ab
    have h₂ : b.val<c.val := bc
    have h₃ : c.val<d.val := cd
    have hd := d.isLt
    omega
  · have h₁ : 26<b.val := ab
    have h₂ : b.val<c.val := bc
    have h₃ : c.val<d.val := cd
    have hd := d.isLt
    omega
  · have h₁ : 27<b.val := ab
    have h₂ : b.val<c.val := bc
    have h₃ : c.val<d.val := cd
    have hd := d.isLt
    omega

theorem reconstruct_eight_twenty_four {G H : DagPathSquare.Graph 8} (dde : DagPathSquare.SameDeck G H)
    (acyc : WellFounded (fun i j=>G i j=true)) (h : DagArcCount.arcCount G Finset.univ=24) :
    DagPathSquare.Iso G H :=
  reconstruct_from_replay allFourReplay dde acyc h

#print axioms reconstruct_eight_twenty_four

end DagEightFour
