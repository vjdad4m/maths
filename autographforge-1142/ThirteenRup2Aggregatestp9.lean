import ThirteenRup2Cstp144
import ThirteenRup2Cstp152

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard9 (j : Fin 16) (r : Fin 16) (h : ((144+j.val)*16+r.val)<4840) : RupLite.checks P ((144+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp144 r
  · exact stp145 r
  · exact stp146 r
  · exact stp147 r
  · exact stp148 r
  · exact stp149 r
  · exact stp150 r
  · exact stp151 r
  · exact stp152 r
  · exact stp153 r
  · exact stp154 r
  · exact stp155 r
  · exact stp156 r
  · exact stp157 r
  · exact stp158 r
  · exact stp159 r

end CubicAttachment.ThirteenPort.Normalize.R2
