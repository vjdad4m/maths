import ThirteenRup2Cstp256
import ThirteenRup2Cstp264

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard16 (j : Fin 16) (r : Fin 16) (h : ((256+j.val)*16+r.val)<4840) : RupLite.checks P ((256+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp256 r
  · exact stp257 r
  · exact stp258 r
  · exact stp259 r
  · exact stp260 r
  · exact stp261 r
  · exact stp262 r
  · exact stp263 r
  · exact stp264 r
  · exact stp265 r
  · exact stp266 r
  · exact stp267 r
  · exact stp268 r
  · exact stp269 r
  · exact stp270 r
  · exact stp271 r

end CubicAttachment.ThirteenPort.Normalize.R2
