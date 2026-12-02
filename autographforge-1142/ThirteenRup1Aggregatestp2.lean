import ThirteenRup1Cstp32
import ThirteenRup1Cstp40

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem stpShard2 (j : Fin 16) (r : Fin 16) (h : ((32+j.val)*16+r.val)<5545) : RupLite.checks P ((32+j.val)*16+r.val)=true := by
  fin_cases j
  · exact stp32 r
  · exact stp33 r
  · exact stp34 r
  · exact stp35 r
  · exact stp36 r
  · exact stp37 r
  · exact stp38 r
  · exact stp39 r
  · exact stp40 r
  · exact stp41 r
  · exact stp42 r
  · exact stp43 r
  · exact stp44 r
  · exact stp45 r
  · exact stp46 r
  · exact stp47 r

end CubicAttachment.ThirteenPort.Normalize.R1
