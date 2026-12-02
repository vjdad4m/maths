import ThirteenRup0Cstp352
import ThirteenRup0Cstp360

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard22 (j : Fin 16) (r : Fin 16) (h : ((352+j.val)*16+r.val)<8260) : RupLite.checks P ((352+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp352 r
  · exact stp353 r
  · exact stp354 r
  · exact stp355 r
  · exact stp356 r
  · exact stp357 r
  · exact stp358 r
  · exact stp359 r
  · exact stp360 r
  · exact stp361 r
  · exact stp362 r
  · exact stp363 r
  · exact stp364 r
  · exact stp365 r
  · exact stp366 r
  · exact stp367 r

end CubicAttachment.ThirteenPort.Normalize.R0
