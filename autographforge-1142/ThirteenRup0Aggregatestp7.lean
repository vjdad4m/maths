import ThirteenRup0Cstp112
import ThirteenRup0Cstp120

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard7 (j : Fin 16) (r : Fin 16) (h : ((112+j.val)*16+r.val)<8260) : RupLite.checks P ((112+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp112 r
  · exact stp113 r
  · exact stp114 r
  · exact stp115 r
  · exact stp116 r
  · exact stp117 r
  · exact stp118 r
  · exact stp119 r
  · exact stp120 r
  · exact stp121 r
  · exact stp122 r
  · exact stp123 r
  · exact stp124 r
  · exact stp125 r
  · exact stp126 r
  · exact stp127 r

end CubicAttachment.ThirteenPort.Normalize.R0
