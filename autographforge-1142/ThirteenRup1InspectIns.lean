import ThirteenRup1Aggregateins0
import ThirteenRup1Aggregateins1
import ThirteenRup1Aggregateins2
import ThirteenRup1Aggregateins3
import ThirteenRup1Aggregateins4
import ThirteenRup1Aggregateins5
import ThirteenRup1Aggregateins6
import ThirteenRup1Aggregateins7
import ThirteenRup1Aggregateins8
import ThirteenRup1Aggregateins9
import ThirteenRup1Aggregateins10

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 35000
theorem insAllProbe (i : ℕ) (hi : i<2766) : (origin i).Valid 1 := by
  have B (b : Fin 11) (j r : Fin 16) (h : ((b.val*16+j.val)*16+r.val)<2766) : (origin ((b.val*16+j.val)*16+r.val)).Valid 1 := by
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
    · have h' : j.val<13 := by change (160+j.val)*16+r.val<2766 at h; omega
      exact insShard10 ⟨j.val,h'⟩ r h
  let b : Fin 11 := ⟨i/256,by omega⟩
  let j : Fin 16 := ⟨(i/16)%16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : ((b.val*16+j.val)*16+r.val)=i := by dsimp [b,j,r]; omega
  rw [←E]
  exact B b j r (E.symm ▸ hi)

end CubicAttachment.ThirteenPort.Normalize.R1
