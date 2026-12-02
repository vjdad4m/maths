import ThirteenRup2Cstp224
import ThirteenRup2Cstp232

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard14 (j : Fin 16) (r : Fin 16) (h : ((224+j.val)*16+r.val)<4840) : RupLite.checks P ((224+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp224 r
  · exact stp225 r
  · exact stp226 r
  · exact stp227 r
  · exact stp228 r
  · exact stp229 r
  · exact stp230 r
  · exact stp231 r
  · exact stp232 r
  · exact stp233 r
  · exact stp234 r
  · exact stp235 r
  · exact stp236 r
  · exact stp237 r
  · exact stp238 r
  · exact stp239 r

end CubicAttachment.ThirteenPort.Normalize.R2
