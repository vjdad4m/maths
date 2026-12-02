import ThirteenRup0Cstp416
import ThirteenRup0Cstp424

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard26 (j : Fin 16) (r : Fin 16) (h : ((416+j.val)*16+r.val)<8260) : RupLite.checks P ((416+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp416 r
  · exact stp417 r
  · exact stp418 r
  · exact stp419 r
  · exact stp420 r
  · exact stp421 r
  · exact stp422 r
  · exact stp423 r
  · exact stp424 r
  · exact stp425 r
  · exact stp426 r
  · exact stp427 r
  · exact stp428 r
  · exact stp429 r
  · exact stp430 r
  · exact stp431 r

end CubicAttachment.ThirteenPort.Normalize.R0
