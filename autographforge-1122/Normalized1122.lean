import PlanarComplementForcing
import OuterConnected

namespace PlanarComplementForcing
open SimpleGraph CubicAttachment

theorem normalized_1122 {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (cograph : CographBurning.Cograph G)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G) : number G≤G.maxDegree :=
  number_le_max_degree G plane (CographBurning.complement_disconnected conn cograph)

#print axioms normalized_1122
end PlanarComplementForcing
