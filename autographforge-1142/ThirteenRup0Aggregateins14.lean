import ThirteenRup0Cins224

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard14 (j : Fin 3) (r : Fin 16) (h : ((224+j.val)*16+r.val)<3631) : (origin ((224+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins224 r
  · exact ins225 r
  · have h' : r.val<15 := by change 3616+r.val<3631 at h; omega
    exact ins226 ⟨r.val,h'⟩

end CubicAttachment.ThirteenPort.Normalize.R0
