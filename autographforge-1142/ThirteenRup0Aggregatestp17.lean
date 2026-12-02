import ThirteenRup0Cstp272
import ThirteenRup0Cstp280

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard17 (j : Fin 16) (r : Fin 16) (h : ((272+j.val)*16+r.val)<8260) : RupLite.checks P ((272+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp272 r
  · exact stp273 r
  · exact stp274 r
  · exact stp275 r
  · exact stp276 r
  · exact stp277 r
  · exact stp278 r
  · exact stp279 r
  · exact stp280 r
  · exact stp281 r
  · exact stp282 r
  · exact stp283 r
  · exact stp284 r
  · exact stp285 r
  · exact stp286 r
  · exact stp287 r

end CubicAttachment.ThirteenPort.Normalize.R0
