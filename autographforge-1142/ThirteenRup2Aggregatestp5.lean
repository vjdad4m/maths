import ThirteenRup2Cstp80
import ThirteenRup2Cstp88

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard5 (j : Fin 16) (r : Fin 16) (h : ((80+j.val)*16+r.val)<4840) : RupLite.checks P ((80+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp80 r
  · exact stp81 r
  · exact stp82 r
  · exact stp83 r
  · exact stp84 r
  · exact stp85 r
  · exact stp86 r
  · exact stp87 r
  · exact stp88 r
  · exact stp89 r
  · exact stp90 r
  · exact stp91 r
  · exact stp92 r
  · exact stp93 r
  · exact stp94 r
  · exact stp95 r

end CubicAttachment.ThirteenPort.Normalize.R2
