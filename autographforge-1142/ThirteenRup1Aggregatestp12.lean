import ThirteenRup1Cstp192
import ThirteenRup1Cstp200

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard12 (j : Fin 16) (r : Fin 16) (h : ((192+j.val)*16+r.val)<5545) : RupLite.checks P ((192+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp192 r
  · exact stp193 r
  · exact stp194 r
  · exact stp195 r
  · exact stp196 r
  · exact stp197 r
  · exact stp198 r
  · exact stp199 r
  · exact stp200 r
  · exact stp201 r
  · exact stp202 r
  · exact stp203 r
  · exact stp204 r
  · exact stp205 r
  · exact stp206 r
  · exact stp207 r

end CubicAttachment.ThirteenPort.Normalize.R1
