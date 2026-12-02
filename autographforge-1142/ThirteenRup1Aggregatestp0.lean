import ThirteenRup1Cstp0
import ThirteenRup1Cstp8

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard0 (j : Fin 16) (r : Fin 16) (h : ((0+j.val)*16+r.val)<5545) : RupLite.checks P ((0+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp0 r
  · exact stp1 r
  · exact stp2 r
  · exact stp3 r
  · exact stp4 r
  · exact stp5 r
  · exact stp6 r
  · exact stp7 r
  · exact stp8 r
  · exact stp9 r
  · exact stp10 r
  · exact stp11 r
  · exact stp12 r
  · exact stp13 r
  · exact stp14 r
  · exact stp15 r

end CubicAttachment.ThirteenPort.Normalize.R1
