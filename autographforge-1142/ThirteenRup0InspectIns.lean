import ThirteenRup0Aggregateins0
import ThirteenRup0Aggregateins1
import ThirteenRup0Aggregateins2
import ThirteenRup0Aggregateins3
import ThirteenRup0Aggregateins4
import ThirteenRup0Aggregateins5
import ThirteenRup0Aggregateins6
import ThirteenRup0Aggregateins7
import ThirteenRup0Aggregateins8
import ThirteenRup0Aggregateins9
import ThirteenRup0Aggregateins10
import ThirteenRup0Aggregateins11
import ThirteenRup0Aggregateins12
import ThirteenRup0Aggregateins13
import ThirteenRup0Aggregateins14

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 35000
theorem insAllProbe (i : ℕ) (hi : i<3631) : (origin i).Valid 0 := by
  have B (b : Fin 15) (j r : Fin 16) (h : ((b.val*16+j.val)*16+r.val)<3631) : (origin ((b.val*16+j.val)*16+r.val)).Valid 0 := by
    fin_cases b
    · exact insShard0 j r h
    · exact insShard1 j r h
    · exact insShard2 j r h
    · exact insShard3 j r h
    · exact insShard4 j r h
    · exact insShard5 j r h
    · exact insShard6 j r h
    · exact insShard7 j r h
    · exact insShard8 j r h
    · exact insShard9 j r h
    · exact insShard10 j r h
    · exact insShard11 j r h
    · exact insShard12 j r h
    · exact insShard13 j r h
    · have h' : j.val<3 := by change (224+j.val)*16+r.val<3631 at h; omega
      exact insShard14 ⟨j.val,h'⟩ r h
  let b : Fin 15 := ⟨i/256,by omega⟩
  let j : Fin 16 := ⟨(i/16)%16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : ((b.val*16+j.val)*16+r.val)=i := by dsimp [b,j,r]; omega
  rw [←E]
  exact B b j r (E.symm ▸ hi)

end CubicAttachment.ThirteenPort.Normalize.R0
