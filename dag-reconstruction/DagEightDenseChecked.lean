import DagEightDensePivot00
import DagEightDensePivot01
import DagEightDensePivot02
import DagEightDensePivot03
import DagEightDensePivot04
import DagEightDensePivot05
import DagEightDensePivot06
import DagEightDensePivot07
import DagEightDensePivot08
import DagEightDensePivot09
import DagEightDensePivot10
import DagEightDensePivot11
import DagEightDensePivot12
import DagEightDensePivot13
import DagEightDensePivot14
import DagEightDensePivot15
import DagEightDensePivot16
import DagEightDensePivot17
import DagEightDensePivot18
import DagEightDensePivot19
import DagEightDensePivot20
import DagEightDensePivot21
import DagEightDensePivot22
import DagEightDensePivot23
import DagEightDensePivot24
import DagEightDensePivot25
import DagEightDensePivot26
import DagEightDensePivot27
import DagEightDensePivot28

namespace DagEightDense
set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem allDenseReplay (a b c : Fin 29) (hab : a≤b) (hbc : b≤c) :
    ∃ w,Verify decoder a b c w := by
  fin_cases a
  · exact pivot00 b c hab hbc
  · exact pivot01 b c hab hbc
  · exact pivot02 b c hab hbc
  · exact pivot03 b c hab hbc
  · exact pivot04 b c hab hbc
  · exact pivot05 b c hab hbc
  · exact pivot06 b c hab hbc
  · exact pivot07 b c hab hbc
  · exact pivot08 b c hab hbc
  · exact pivot09 b c hab hbc
  · exact pivot10 b c hab hbc
  · exact pivot11 b c hab hbc
  · exact pivot12 b c hab hbc
  · exact pivot13 b c hab hbc
  · exact pivot14 b c hab hbc
  · exact pivot15 b c hab hbc
  · exact pivot16 b c hab hbc
  · exact pivot17 b c hab hbc
  · exact pivot18 b c hab hbc
  · exact pivot19 b c hab hbc
  · exact pivot20 b c hab hbc
  · exact pivot21 b c hab hbc
  · exact pivot22 b c hab hbc
  · exact pivot23 b c hab hbc
  · exact pivot24 b c hab hbc
  · exact pivot25 b c hab hbc
  · exact pivot26 b c hab hbc
  · exact pivot27 b c hab hbc
  · exact pivot28 b c hab hbc

theorem reconstruct_eight_dense {G H : DagPathSquare.Graph 8} (deck : DagPathSquare.SameDeck G H)
    (acyc : WellFounded (fun i j=>G i j=true)) (dense : 25≤DagArcCount.arcCount G Finset.univ) :
    DagPathSquare.Iso G H :=
  reconstruct_from_replay allDenseReplay deck acyc dense

#print axioms reconstruct_eight_dense

end DagEightDense
