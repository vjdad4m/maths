import CardinalityTwelveNineTiedThreeNoCoreTriplesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveNineTiedThreeRootWires0 : List (ℕ × MaskRewire 12) := [(7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10, 11]),
  (22,[3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires1 : List (ℕ × MaskRewire 12) := [(25,[0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10, 11]),
  (26,[3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10, 11]),
  (28,[3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10, 11]),
  (35,[0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10, 11]),
  (37,[0, 3, 1, 4, 5, 2, 6, 7, 8, 9, 10, 11]),
  (38,[3, 0, 1, 4, 5, 2, 6, 7, 8, 9, 10, 11]),
  (41,[0, 3, 4, 1, 5, 2, 6, 7, 8, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires2 : List (ℕ × MaskRewire 12) := [(42,[3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10, 11]),
  (44,[3, 4, 0, 1, 5, 2, 6, 7, 8, 9, 10, 11]),
  (49,[0, 3, 4, 5, 1, 2, 6, 7, 8, 9, 10, 11]),
  (50,[3, 0, 4, 5, 1, 2, 6, 7, 8, 9, 10, 11]),
  (52,[3, 4, 0, 5, 1, 2, 6, 7, 8, 9, 10, 11]),
  (56,[3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11]),
  (67,[0, 1, 3, 4, 5, 6, 2, 7, 8, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires3 : List (ℕ × MaskRewire 12) := [(69,[0, 3, 1, 4, 5, 6, 2, 7, 8, 9, 10, 11]),
  (70,[3, 0, 1, 4, 5, 6, 2, 7, 8, 9, 10, 11]),
  (73,[0, 3, 4, 1, 5, 6, 2, 7, 8, 9, 10, 11]),
  (74,[3, 0, 4, 1, 5, 6, 2, 7, 8, 9, 10, 11]),
  (76,[3, 4, 0, 1, 5, 6, 2, 7, 8, 9, 10, 11]),
  (81,[0, 3, 4, 5, 1, 6, 2, 7, 8, 9, 10, 11]),
  (82,[3, 0, 4, 5, 1, 6, 2, 7, 8, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires4 : List (ℕ × MaskRewire 12) := [(84,[3, 4, 0, 5, 1, 6, 2, 7, 8, 9, 10, 11]),
  (88,[3, 4, 5, 0, 1, 6, 2, 7, 8, 9, 10, 11]),
  (97,[0, 3, 4, 5, 6, 1, 2, 7, 8, 9, 10, 11]),
  (98,[3, 0, 4, 5, 6, 1, 2, 7, 8, 9, 10, 11]),
  (100,[3, 4, 0, 5, 6, 1, 2, 7, 8, 9, 10, 11]),
  (104,[3, 4, 5, 0, 6, 1, 2, 7, 8, 9, 10, 11]),
  (112,[3, 4, 5, 6, 0, 1, 2, 7, 8, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires5 : List (ℕ × MaskRewire 12) := [(131,[0, 1, 3, 4, 5, 6, 7, 2, 8, 9, 10, 11]),
  (133,[0, 3, 1, 4, 5, 6, 7, 2, 8, 9, 10, 11]),
  (134,[3, 0, 1, 4, 5, 6, 7, 2, 8, 9, 10, 11]),
  (137,[0, 3, 4, 1, 5, 6, 7, 2, 8, 9, 10, 11]),
  (138,[3, 0, 4, 1, 5, 6, 7, 2, 8, 9, 10, 11]),
  (140,[3, 4, 0, 1, 5, 6, 7, 2, 8, 9, 10, 11]),
  (145,[0, 3, 4, 5, 1, 6, 7, 2, 8, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires6 : List (ℕ × MaskRewire 12) := [(146,[3, 0, 4, 5, 1, 6, 7, 2, 8, 9, 10, 11]),
  (148,[3, 4, 0, 5, 1, 6, 7, 2, 8, 9, 10, 11]),
  (152,[3, 4, 5, 0, 1, 6, 7, 2, 8, 9, 10, 11]),
  (161,[0, 3, 4, 5, 6, 1, 7, 2, 8, 9, 10, 11]),
  (162,[3, 0, 4, 5, 6, 1, 7, 2, 8, 9, 10, 11]),
  (164,[3, 4, 0, 5, 6, 1, 7, 2, 8, 9, 10, 11]),
  (168,[3, 4, 5, 0, 6, 1, 7, 2, 8, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires7 : List (ℕ × MaskRewire 12) := [(176,[3, 4, 5, 6, 0, 1, 7, 2, 8, 9, 10, 11]),
  (193,[0, 3, 4, 5, 6, 7, 1, 2, 8, 9, 10, 11]),
  (194,[3, 0, 4, 5, 6, 7, 1, 2, 8, 9, 10, 11]),
  (196,[3, 4, 0, 5, 6, 7, 1, 2, 8, 9, 10, 11]),
  (200,[3, 4, 5, 0, 6, 7, 1, 2, 8, 9, 10, 11]),
  (208,[3, 4, 5, 6, 0, 7, 1, 2, 8, 9, 10, 11]),
  (224,[3, 4, 5, 6, 7, 0, 1, 2, 8, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires8 : List (ℕ × MaskRewire 12) := [(259,[0, 1, 3, 4, 5, 6, 7, 8, 2, 9, 10, 11]),
  (261,[0, 3, 1, 4, 5, 6, 7, 8, 2, 9, 10, 11]),
  (262,[3, 0, 1, 4, 5, 6, 7, 8, 2, 9, 10, 11]),
  (265,[0, 3, 4, 1, 5, 6, 7, 8, 2, 9, 10, 11]),
  (266,[3, 0, 4, 1, 5, 6, 7, 8, 2, 9, 10, 11]),
  (268,[3, 4, 0, 1, 5, 6, 7, 8, 2, 9, 10, 11]),
  (273,[0, 3, 4, 5, 1, 6, 7, 8, 2, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires9 : List (ℕ × MaskRewire 12) := [(274,[3, 0, 4, 5, 1, 6, 7, 8, 2, 9, 10, 11]),
  (276,[3, 4, 0, 5, 1, 6, 7, 8, 2, 9, 10, 11]),
  (280,[3, 4, 5, 0, 1, 6, 7, 8, 2, 9, 10, 11]),
  (289,[0, 3, 4, 5, 6, 1, 7, 8, 2, 9, 10, 11]),
  (290,[3, 0, 4, 5, 6, 1, 7, 8, 2, 9, 10, 11]),
  (292,[3, 4, 0, 5, 6, 1, 7, 8, 2, 9, 10, 11]),
  (296,[3, 4, 5, 0, 6, 1, 7, 8, 2, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires10 : List (ℕ × MaskRewire 12) := [(304,[3, 4, 5, 6, 0, 1, 7, 8, 2, 9, 10, 11]),
  (321,[0, 3, 4, 5, 6, 7, 1, 8, 2, 9, 10, 11]),
  (322,[3, 0, 4, 5, 6, 7, 1, 8, 2, 9, 10, 11]),
  (324,[3, 4, 0, 5, 6, 7, 1, 8, 2, 9, 10, 11]),
  (328,[3, 4, 5, 0, 6, 7, 1, 8, 2, 9, 10, 11]),
  (336,[3, 4, 5, 6, 0, 7, 1, 8, 2, 9, 10, 11]),
  (352,[3, 4, 5, 6, 7, 0, 1, 8, 2, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires11 : List (ℕ × MaskRewire 12) := [(385,[0, 3, 4, 5, 6, 7, 8, 1, 2, 9, 10, 11]),
  (386,[3, 0, 4, 5, 6, 7, 8, 1, 2, 9, 10, 11]),
  (388,[3, 4, 0, 5, 6, 7, 8, 1, 2, 9, 10, 11]),
  (392,[3, 4, 5, 0, 6, 7, 8, 1, 2, 9, 10, 11]),
  (400,[3, 4, 5, 6, 0, 7, 8, 1, 2, 9, 10, 11]),
  (416,[3, 4, 5, 6, 7, 0, 8, 1, 2, 9, 10, 11]),
  (448,[3, 4, 5, 6, 7, 8, 0, 1, 2, 9, 10, 11])]

def cardinalityTwelveNineTiedThreeRootWires : List (ℕ × MaskRewire 12) := cardinalityTwelveNineTiedThreeRootWires0 ++ cardinalityTwelveNineTiedThreeRootWires1 ++ cardinalityTwelveNineTiedThreeRootWires2 ++ cardinalityTwelveNineTiedThreeRootWires3 ++ cardinalityTwelveNineTiedThreeRootWires4 ++ cardinalityTwelveNineTiedThreeRootWires5 ++ cardinalityTwelveNineTiedThreeRootWires6 ++ cardinalityTwelveNineTiedThreeRootWires7 ++ cardinalityTwelveNineTiedThreeRootWires8 ++ cardinalityTwelveNineTiedThreeRootWires9 ++ cardinalityTwelveNineTiedThreeRootWires10 ++ cardinalityTwelveNineTiedThreeRootWires11

end UnionClosedBoundary.FiniteMask
