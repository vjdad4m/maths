import ThirteenRup0Cins32
import ThirteenRup0Cins40

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard2 (j : Fin 16) (r : Fin 16) (h : ((32+j.val)*16+r.val)<3631) : (origin ((32+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins32 r
  · exact ins33 r
  · exact ins34 r
  · exact ins35 r
  · exact ins36 r
  · exact ins37 r
  · exact ins38 r
  · exact ins39 r
  · exact ins40 r
  · exact ins41 r
  · exact ins42 r
  · exact ins43 r
  · exact ins44 r
  · exact ins45 r
  · exact ins46 r
  · exact ins47 r

end CubicAttachment.ThirteenPort.Normalize.R0
