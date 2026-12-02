import ThirteenRup0Cstp48
import ThirteenRup0Cstp56

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard3 (j : Fin 16) (r : Fin 16) (h : ((48+j.val)*16+r.val)<8260) : RupLite.checks P ((48+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp48 r
  · exact stp49 r
  · exact stp50 r
  · exact stp51 r
  · exact stp52 r
  · exact stp53 r
  · exact stp54 r
  · exact stp55 r
  · exact stp56 r
  · exact stp57 r
  · exact stp58 r
  · exact stp59 r
  · exact stp60 r
  · exact stp61 r
  · exact stp62 r
  · exact stp63 r

end CubicAttachment.ThirteenPort.Normalize.R0
