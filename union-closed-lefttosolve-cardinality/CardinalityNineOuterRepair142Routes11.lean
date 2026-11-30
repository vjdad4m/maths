import CardinalityNineOuterRepair142Routes11Part0
import CardinalityNineOuterRepair142Routes11Part1
import CardinalityNineOuterRepair142Routes11Part2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

def nineOuterRepairRoutes142Group11 : NineOuterRoutes := nineOuterRepairRoutes142Group11Part0 ++ nineOuterRepairRoutes142Group11Part1 ++ nineOuterRepairRoutes142Group11Part2
theorem nineOuterRepairRoutes142Group11_ok : ∀ r∈nineOuterRepairRoutes142Group11, ∀ a∈outerSlots nineOuterRepairShape142 6, a|||r.1≠r.1 →
      checkOuterRoute nineOuterRepairShape142 nineOuterRepairCases142 [r] r.1 a := by
  intro r m
  simp only [nineOuterRepairRoutes142Group11,List.mem_append] at m
  rcases m with (m|m)|m
  · exact nineOuterRepairRoutes142Group11Part0_ok r m
  · exact nineOuterRepairRoutes142Group11Part1_ok r m
  · exact nineOuterRepairRoutes142Group11Part2_ok r m

end UnionClosedBoundary.FiniteMask
