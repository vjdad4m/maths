import ThirteenRup2Aggregateins0
import ThirteenRup2Aggregateins1
import ThirteenRup2Aggregateins2
import ThirteenRup2Aggregateins3
import ThirteenRup2Aggregateins4
import ThirteenRup2Aggregateins5
import ThirteenRup2Aggregateins6
import ThirteenRup2Aggregateins7
import ThirteenRup2Aggregateins8
import ThirteenRup2Aggregateins9
import ThirteenRup2Aggregateins10

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 35000
theorem insAllProbe (i : ℕ) (hi : i<2629) : (origin i).Valid 2 := by
  have B (b : Fin 11) (j r : Fin 16) (h : ((b.val*16+j.val)*16+r.val)<2629) : (origin ((b.val*16+j.val)*16+r.val)).Valid 2 := by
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
    · have h' : j.val<5 := by change (160+j.val)*16+r.val<2629 at h; omega
      exact insShard10 ⟨j.val,h'⟩ r h
  let b : Fin 11 := ⟨i/256,by omega⟩
  let j : Fin 16 := ⟨(i/16)%16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : ((b.val*16+j.val)*16+r.val)=i := by dsimp [b,j,r]; omega
  rw [←E]
  exact B b j r (E.symm ▸ hi)

end CubicAttachment.ThirteenPort.Normalize.R2
