import NineteenBridgeAmbientDraw0
import NineteenBridgeAmbientDraw1
import NineteenBridgeAmbientDraw2
import NineteenBridgeAmbientDraw3
import NineteenBridgeAmbientDraw4
import NineteenBridgeAmbientDraw5
import NineteenBridgeAmbientDraw6
import NineteenBridgeAmbientDraw7

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph PlanarCertificates PlaneDiagram
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem ambient_planar (m : Model) : PlanarTheorem.HasIndependentEdgeDrawing (ambient m) := by
  fin_cases m
  · exact ambient_planar0
  · exact ambient_planar1
  · exact ambient_planar2
  · exact ambient_planar3
  · exact ambient_planar4
  · exact ambient_planar5
  · exact ambient_planar6
  · exact ambient_planar7
  · exact ambient_planar8
  · exact ambient_planar9
  · exact ambient_planar10
  · exact ambient_planar11
  · exact ambient_planar12
  · exact ambient_planar13
  · exact ambient_planar14
  · exact ambient_planar15
  · exact ambient_planar16
  · exact ambient_planar17
  · exact ambient_planar18
  · exact ambient_planar19
  · exact ambient_planar20
  · exact ambient_planar21
  · exact ambient_planar22
  · exact ambient_planar23
  · exact ambient_planar24
  · exact ambient_planar25
  · exact ambient_planar26
  · exact ambient_planar27
  · exact ambient_planar28

#print axioms ambient_planar
end CubicAttachment.NineteenBridge
