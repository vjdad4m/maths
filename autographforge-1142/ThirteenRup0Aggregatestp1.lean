import ThirteenRup0Cstp16
import ThirteenRup0Cstp24

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard1 (j : Fin 16) (r : Fin 16) (h : ((16+j.val)*16+r.val)<8260) : RupLite.checks P ((16+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp16 r
  · exact stp17 r
  · exact stp18 r
  · exact stp19 r
  · exact stp20 r
  · exact stp21 r
  · exact stp22 r
  · exact stp23 r
  · exact stp24 r
  · exact stp25 r
  · exact stp26 r
  · exact stp27 r
  · exact stp28 r
  · exact stp29 r
  · exact stp30 r
  · exact stp31 r

end CubicAttachment.ThirteenPort.Normalize.R0
