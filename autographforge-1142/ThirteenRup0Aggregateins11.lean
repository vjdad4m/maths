import ThirteenRup0Cins176
import ThirteenRup0Cins184

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem insShard11 (j : Fin 16) (r : Fin 16) (h : ((176+j.val)*16+r.val)<3631) : (origin ((176+j.val)*16+r.val)).Valid 0 := by
  fin_cases j
  · exact ins176 r
  · exact ins177 r
  · exact ins178 r
  · exact ins179 r
  · exact ins180 r
  · exact ins181 r
  · exact ins182 r
  · exact ins183 r
  · exact ins184 r
  · exact ins185 r
  · exact ins186 r
  · exact ins187 r
  · exact ins188 r
  · exact ins189 r
  · exact ins190 r
  · exact ins191 r

end CubicAttachment.ThirteenPort.Normalize.R0
