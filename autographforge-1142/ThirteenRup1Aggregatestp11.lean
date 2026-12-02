import ThirteenRup1Cstp176
import ThirteenRup1Cstp184

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard11 (j : Fin 16) (r : Fin 16) (h : ((176+j.val)*16+r.val)<5545) : RupLite.checks P ((176+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp176 r
  · exact stp177 r
  · exact stp178 r
  · exact stp179 r
  · exact stp180 r
  · exact stp181 r
  · exact stp182 r
  · exact stp183 r
  · exact stp184 r
  · exact stp185 r
  · exact stp186 r
  · exact stp187 r
  · exact stp188 r
  · exact stp189 r
  · exact stp190 r
  · exact stp191 r

end CubicAttachment.ThirteenPort.Normalize.R1
