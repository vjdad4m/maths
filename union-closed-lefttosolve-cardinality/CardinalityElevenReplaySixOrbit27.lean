import CardinalityElevenReplaySixOrbit27Part0
import CardinalityElevenReplaySixOrbit27Part1
import CardinalityElevenReplaySixOrbit27Part2
import CardinalityElevenReplaySixOrbit27Part3
import CardinalityElevenReplaySixOrbit27Part4
import CardinalityElevenReplaySixOrbit27Part5
import CardinalityElevenReplaySixOrbit27Part6
import CardinalityElevenReplaySixOrbit27Part7
import CardinalityElevenReplaySixOrbit27Part8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

theorem cardinalityElevenReplaySixOrbitOK27 : ∀ b∈cardinalityElevenReplaySixWires27, orbitChoiceValid cardinalityElevenReplaySixShape cardinalityElevenReplaySixFix27 201 b := by
  intro b h
  simp only [cardinalityElevenReplaySixWires27,List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact cardinalityElevenReplaySixOrbitOK27Part0 b h
  · exact cardinalityElevenReplaySixOrbitOK27Part1 b h
  · exact cardinalityElevenReplaySixOrbitOK27Part2 b h
  · exact cardinalityElevenReplaySixOrbitOK27Part3 b h
  · exact cardinalityElevenReplaySixOrbitOK27Part4 b h
  · exact cardinalityElevenReplaySixOrbitOK27Part5 b h
  · exact cardinalityElevenReplaySixOrbitOK27Part6 b h
  · exact cardinalityElevenReplaySixOrbitOK27Part7 b h
  · exact cardinalityElevenReplaySixOrbitOK27Part8 b h

end UnionClosedBoundary.FiniteMask
