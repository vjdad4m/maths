import ThirteenRup0Cstp496
import ThirteenRup0Cstp504

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard31 (j : Fin 16) (r : Fin 16) (h : ((496+j.val)*16+r.val)<8260) : RupLite.checks P ((496+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp496 r
  · exact stp497 r
  · exact stp498 r
  · exact stp499 r
  · exact stp500 r
  · exact stp501 r
  · exact stp502 r
  · exact stp503 r
  · exact stp504 r
  · exact stp505 r
  · exact stp506 r
  · exact stp507 r
  · exact stp508 r
  · exact stp509 r
  · exact stp510 r
  · exact stp511 r

end CubicAttachment.ThirteenPort.Normalize.R0
