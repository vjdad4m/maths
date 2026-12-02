import ThirteenRup2Aggregatestp0
import ThirteenRup2Aggregatestp1
import ThirteenRup2Aggregatestp2
import ThirteenRup2Aggregatestp3
import ThirteenRup2Aggregatestp4
import ThirteenRup2Aggregatestp5
import ThirteenRup2Aggregatestp6
import ThirteenRup2Aggregatestp7
import ThirteenRup2Aggregatestp8
import ThirteenRup2Aggregatestp9
import ThirteenRup2Aggregatestp10
import ThirteenRup2Aggregatestp11
import ThirteenRup2Aggregatestp12
import ThirteenRup2Aggregatestp13
import ThirteenRup2Aggregatestp14
import ThirteenRup2Aggregatestp15
import ThirteenRup2Aggregatestp16
import ThirteenRup2Aggregatestp17
import ThirteenRup2Aggregatestp18

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 35000
theorem stpAllProbe (i : ℕ) (hi : i<4840) : RupLite.checks P i=true := by
  have B (b : Fin 19) (j r : Fin 16) (h : ((b.val*16+j.val)*16+r.val)<4840) : RupLite.checks P ((b.val*16+j.val)*16+r.val)=true := by
    fin_cases b
    · exact stpShard0 j r h
    · exact stpShard1 j r h
    · exact stpShard2 j r h
    · exact stpShard3 j r h
    · exact stpShard4 j r h
    · exact stpShard5 j r h
    · exact stpShard6 j r h
    · exact stpShard7 j r h
    · exact stpShard8 j r h
    · exact stpShard9 j r h
    · exact stpShard10 j r h
    · exact stpShard11 j r h
    · exact stpShard12 j r h
    · exact stpShard13 j r h
    · exact stpShard14 j r h
    · exact stpShard15 j r h
    · exact stpShard16 j r h
    · exact stpShard17 j r h
    · have h' : j.val<15 := by change (288+j.val)*16+r.val<4840 at h; omega
      exact stpShard18 ⟨j.val,h'⟩ r h
  let b : Fin 19 := ⟨i/256,by omega⟩
  let j : Fin 16 := ⟨(i/16)%16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : ((b.val*16+j.val)*16+r.val)=i := by dsimp [b,j,r]; omega
  rw [←E]
  exact B b j r (E.symm ▸ hi)

end CubicAttachment.ThirteenPort.Normalize.R2
