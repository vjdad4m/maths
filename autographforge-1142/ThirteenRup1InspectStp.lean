import ThirteenRup1Aggregatestp0
import ThirteenRup1Aggregatestp1
import ThirteenRup1Aggregatestp2
import ThirteenRup1Aggregatestp3
import ThirteenRup1Aggregatestp4
import ThirteenRup1Aggregatestp5
import ThirteenRup1Aggregatestp6
import ThirteenRup1Aggregatestp7
import ThirteenRup1Aggregatestp8
import ThirteenRup1Aggregatestp9
import ThirteenRup1Aggregatestp10
import ThirteenRup1Aggregatestp11
import ThirteenRup1Aggregatestp12
import ThirteenRup1Aggregatestp13
import ThirteenRup1Aggregatestp14
import ThirteenRup1Aggregatestp15
import ThirteenRup1Aggregatestp16
import ThirteenRup1Aggregatestp17
import ThirteenRup1Aggregatestp18
import ThirteenRup1Aggregatestp19
import ThirteenRup1Aggregatestp20
import ThirteenRup1Aggregatestp21

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 35000
theorem stpAllProbe (i : ℕ) (hi : i<5545) : RupLite.checks P i=true := by
  have B (b : Fin 22) (j r : Fin 16) (h : ((b.val*16+j.val)*16+r.val)<5545) : RupLite.checks P ((b.val*16+j.val)*16+r.val)=true := by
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
    · exact stpShard18 j r h
    · exact stpShard19 j r h
    · exact stpShard20 j r h
    · have h' : j.val<11 := by change (336+j.val)*16+r.val<5545 at h; omega
      exact stpShard21 ⟨j.val,h'⟩ r h
  let b : Fin 22 := ⟨i/256,by omega⟩
  let j : Fin 16 := ⟨(i/16)%16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : ((b.val*16+j.val)*16+r.val)=i := by dsimp [b,j,r]; omega
  rw [←E]
  exact B b j r (E.symm ▸ hi)

end CubicAttachment.ThirteenPort.Normalize.R1
