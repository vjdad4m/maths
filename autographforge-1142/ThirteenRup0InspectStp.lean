import ThirteenRup0Aggregatestp0
import ThirteenRup0Aggregatestp1
import ThirteenRup0Aggregatestp2
import ThirteenRup0Aggregatestp3
import ThirteenRup0Aggregatestp4
import ThirteenRup0Aggregatestp5
import ThirteenRup0Aggregatestp6
import ThirteenRup0Aggregatestp7
import ThirteenRup0Aggregatestp8
import ThirteenRup0Aggregatestp9
import ThirteenRup0Aggregatestp10
import ThirteenRup0Aggregatestp11
import ThirteenRup0Aggregatestp12
import ThirteenRup0Aggregatestp13
import ThirteenRup0Aggregatestp14
import ThirteenRup0Aggregatestp15
import ThirteenRup0Aggregatestp16
import ThirteenRup0Aggregatestp17
import ThirteenRup0Aggregatestp18
import ThirteenRup0Aggregatestp19
import ThirteenRup0Aggregatestp20
import ThirteenRup0Aggregatestp21
import ThirteenRup0Aggregatestp22
import ThirteenRup0Aggregatestp23
import ThirteenRup0Aggregatestp24
import ThirteenRup0Aggregatestp25
import ThirteenRup0Aggregatestp26
import ThirteenRup0Aggregatestp27
import ThirteenRup0Aggregatestp28
import ThirteenRup0Aggregatestp29
import ThirteenRup0Aggregatestp30
import ThirteenRup0Aggregatestp31
import ThirteenRup0Aggregatestp32

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
set_option maxRecDepth 35000
theorem stpAllProbe (i : ℕ) (hi : i<8260) : RupLite.checks P i=true := by
  have B (b : Fin 33) (j r : Fin 16) (h : ((b.val*16+j.val)*16+r.val)<8260) : RupLite.checks P ((b.val*16+j.val)*16+r.val)=true := by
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
    · exact stpShard21 j r h
    · exact stpShard22 j r h
    · exact stpShard23 j r h
    · exact stpShard24 j r h
    · exact stpShard25 j r h
    · exact stpShard26 j r h
    · exact stpShard27 j r h
    · exact stpShard28 j r h
    · exact stpShard29 j r h
    · exact stpShard30 j r h
    · exact stpShard31 j r h
    · have h' : j.val<5 := by change (512+j.val)*16+r.val<8260 at h; omega
      exact stpShard32 ⟨j.val,h'⟩ r h
  let b : Fin 33 := ⟨i/256,by omega⟩
  let j : Fin 16 := ⟨(i/16)%16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : ((b.val*16+j.val)*16+r.val)=i := by dsimp [b,j,r]; omega
  rw [←E]
  exact B b j r (E.symm ▸ hi)

end CubicAttachment.ThirteenPort.Normalize.R0
