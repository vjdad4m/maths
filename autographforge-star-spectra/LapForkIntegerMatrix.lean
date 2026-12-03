import LapForkWitness
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000

def forkInt : Matrix (Fin 5) (Fin 5) ℤ :=
    !![3,-1,-1,-1,0;
       -1,1,0,0,0;
       -1,0,1,0,0;
       -1,0,0,2,-1;
       0,0,0,-1,1]

theorem fork_lap_int (i j : Fin 5) :
    (forkGraph.lapMatrix ℤ) i j=forkInt i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

#print axioms fork_lap_int
end LapComplement
