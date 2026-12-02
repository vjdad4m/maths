import ThirteenRup0Cstp336
import ThirteenRup0Cstp344

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard21 (j : Fin 16) (r : Fin 16) (h : ((336+j.val)*16+r.val)<8260) : RupLite.checks P ((336+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp336 r
  · exact stp337 r
  · exact stp338 r
  · exact stp339 r
  · exact stp340 r
  · exact stp341 r
  · exact stp342 r
  · exact stp343 r
  · exact stp344 r
  · exact stp345 r
  · exact stp346 r
  · exact stp347 r
  · exact stp348 r
  · exact stp349 r
  · exact stp350 r
  · exact stp351 r

end CubicAttachment.ThirteenPort.Normalize.R0
