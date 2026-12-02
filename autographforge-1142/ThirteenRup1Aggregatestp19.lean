import ThirteenRup1Cstp304
import ThirteenRup1Cstp312

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard19 (j : Fin 16) (r : Fin 16) (h : ((304+j.val)*16+r.val)<5545) : RupLite.checks P ((304+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp304 r
  · exact stp305 r
  · exact stp306 r
  · exact stp307 r
  · exact stp308 r
  · exact stp309 r
  · exact stp310 r
  · exact stp311 r
  · exact stp312 r
  · exact stp313 r
  · exact stp314 r
  · exact stp315 r
  · exact stp316 r
  · exact stp317 r
  · exact stp318 r
  · exact stp319 r

end CubicAttachment.ThirteenPort.Normalize.R1
