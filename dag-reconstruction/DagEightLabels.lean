import DagArcCount
import DagRecognize
import DagSevenBase
import Mathlib.Tactic.FinCases

open Finset DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagArcCount

namespace DagEightDense
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

def pair : Fin 28 → Fin 8 × Fin 8 :=
  ![(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),
    (0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6),
    (0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7)]

def index (i j : Fin 8) : ℕ := j.val*(j.val-1)/2+i.val
theorem pair_lt (p : Fin 28) : (pair p).1<(pair p).2 := by
  fin_cases p <;> decide
theorem pair_index (p : Fin 28) : index (pair p).1 (pair p).2=p.val := by
  fin_cases p <;> decide
theorem pair_inj : Function.Injective pair := by
  intro a b eq
  apply Fin.ext
  rw [←pair_index a,←pair_index b,eq]
theorem pair_ex (i j : Fin 8) (h : i<j) : ∃ p,pair p=(i,j) := by
  fin_cases i <;> fin_cases j
  · exact False.elim ((by decide : ¬((0:Fin 8)<0)) h)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨10,rfl⟩
  · exact ⟨15,rfl⟩
  · exact ⟨21,rfl⟩
  · exact False.elim ((by decide : ¬((1:Fin 8)<0)) h)
  · exact False.elim ((by decide : ¬((1:Fin 8)<1)) h)
  · exact ⟨2,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨11,rfl⟩
  · exact ⟨16,rfl⟩
  · exact ⟨22,rfl⟩
  · exact False.elim ((by decide : ¬((2:Fin 8)<0)) h)
  · exact False.elim ((by decide : ¬((2:Fin 8)<1)) h)
  · exact False.elim ((by decide : ¬((2:Fin 8)<2)) h)
  · exact ⟨5,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨12,rfl⟩
  · exact ⟨17,rfl⟩
  · exact ⟨23,rfl⟩
  · exact False.elim ((by decide : ¬((3:Fin 8)<0)) h)
  · exact False.elim ((by decide : ¬((3:Fin 8)<1)) h)
  · exact False.elim ((by decide : ¬((3:Fin 8)<2)) h)
  · exact False.elim ((by decide : ¬((3:Fin 8)<3)) h)
  · exact ⟨9,rfl⟩
  · exact ⟨13,rfl⟩
  · exact ⟨18,rfl⟩
  · exact ⟨24,rfl⟩
  · exact False.elim ((by decide : ¬((4:Fin 8)<0)) h)
  · exact False.elim ((by decide : ¬((4:Fin 8)<1)) h)
  · exact False.elim ((by decide : ¬((4:Fin 8)<2)) h)
  · exact False.elim ((by decide : ¬((4:Fin 8)<3)) h)
  · exact False.elim ((by decide : ¬((4:Fin 8)<4)) h)
  · exact ⟨14,rfl⟩
  · exact ⟨19,rfl⟩
  · exact ⟨25,rfl⟩
  · exact False.elim ((by decide : ¬((5:Fin 8)<0)) h)
  · exact False.elim ((by decide : ¬((5:Fin 8)<1)) h)
  · exact False.elim ((by decide : ¬((5:Fin 8)<2)) h)
  · exact False.elim ((by decide : ¬((5:Fin 8)<3)) h)
  · exact False.elim ((by decide : ¬((5:Fin 8)<4)) h)
  · exact False.elim ((by decide : ¬((5:Fin 8)<5)) h)
  · exact ⟨20,rfl⟩
  · exact ⟨26,rfl⟩
  · exact False.elim ((by decide : ¬((6:Fin 8)<0)) h)
  · exact False.elim ((by decide : ¬((6:Fin 8)<1)) h)
  · exact False.elim ((by decide : ¬((6:Fin 8)<2)) h)
  · exact False.elim ((by decide : ¬((6:Fin 8)<3)) h)
  · exact False.elim ((by decide : ¬((6:Fin 8)<4)) h)
  · exact False.elim ((by decide : ¬((6:Fin 8)<5)) h)
  · exact False.elim ((by decide : ¬((6:Fin 8)<6)) h)
  · exact ⟨27,rfl⟩
  · exact False.elim ((by decide : ¬((7:Fin 8)<0)) h)
  · exact False.elim ((by decide : ¬((7:Fin 8)<1)) h)
  · exact False.elim ((by decide : ¬((7:Fin 8)<2)) h)
  · exact False.elim ((by decide : ¬((7:Fin 8)<3)) h)
  · exact False.elim ((by decide : ¬((7:Fin 8)<4)) h)
  · exact False.elim ((by decide : ¬((7:Fin 8)<5)) h)
  · exact False.elim ((by decide : ¬((7:Fin 8)<6)) h)
  · exact False.elim ((by decide : ¬((7:Fin 8)<7)) h)

end DagEightDense
