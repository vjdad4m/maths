import ThirteenRup2Cins48
import ThirteenRup2Cins56

namespace CubicAttachment.ThirteenPort.Normalize.R2
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard3 (j : Fin 16) (r : Fin 16) (h : ((48+j.val)*16+r.val)<2629) : (origin ((48+j.val)*16+r.val)).Valid 2 := by
  fin_cases j
  · exact ins48 r
  · exact ins49 r
  · exact ins50 r
  · exact ins51 r
  · exact ins52 r
  · exact ins53 r
  · exact ins54 r
  · exact ins55 r
  · exact ins56 r
  · exact ins57 r
  · exact ins58 r
  · exact ins59 r
  · exact ins60 r
  · exact ins61 r
  · exact ins62 r
  · exact ins63 r

end CubicAttachment.ThirteenPort.Normalize.R2
