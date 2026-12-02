import ThirteenRup1Cstp240
import ThirteenRup1Cstp248

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard15 (j : Fin 16) (r : Fin 16) (h : ((240+j.val)*16+r.val)<5545) : RupLite.checks P ((240+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp240 r
  · exact stp241 r
  · exact stp242 r
  · exact stp243 r
  · exact stp244 r
  · exact stp245 r
  · exact stp246 r
  · exact stp247 r
  · exact stp248 r
  · exact stp249 r
  · exact stp250 r
  · exact stp251 r
  · exact stp252 r
  · exact stp253 r
  · exact stp254 r
  · exact stp255 r

end CubicAttachment.ThirteenPort.Normalize.R1
