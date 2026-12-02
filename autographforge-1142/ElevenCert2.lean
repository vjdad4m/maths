import ElevenInputs
import Mathlib.Tactic.FinCases

namespace CubicAttachment.ElevenPort.Cert2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

private def lit (x : Int) : Literal Atom :=
  (⟨(x.natAbs-1)%28,Nat.mod_lt _ (by decide)⟩, decide (0<x))

private def initial : Array (Origin × List Int) := #[
(.degree 2 [false,false,false,false,false,false,false],[1,2,3,4,5,6,7]),
(.degree 2 [false,false,false,false,false,true,true],[1,2,3,4,5,-6,-7]),
(.degree 2 [false,false,false,false,true,true,false],[1,2,3,4,-5,-6,7]),
(.degree 2 [false,false,false,false,true,true,true],[1,2,3,4,-5,-6,-7]),
(.degree 2 [false,false,false,true,true,true,false],[1,2,3,-4,-5,-6,7]),
(.degree 2 [false,false,false,true,true,true,true],[1,2,3,-4,-5,-6,-7]),
(.degree 2 [false,false,true,true,true,true,false],[1,2,-3,-4,-5,-6,7]),
(.degree 2 [false,false,true,true,true,true,true],[1,2,-3,-4,-5,-6,-7]),
(.degree 2 [false,true,false,false,false,false,true],[1,-2,3,4,5,6,-7]),
(.degree 2 [false,true,false,false,true,true,false],[1,-2,3,4,-5,-6,7]),
(.degree 2 [false,true,true,true,true,true,false],[1,-2,-3,-4,-5,-6,7]),
(.degree 3 [false,false,false,false,false,false,false],[1,8,9,10,11,12,13]),
(.degree 3 [false,false,false,false,false,true,true],[1,8,9,10,11,-12,-13]),
(.degree 3 [false,false,false,false,true,true,true],[1,8,9,10,-11,-12,-13]),
(.degree 3 [false,false,false,true,false,false,true],[1,8,9,-10,11,12,-13]),
(.degree 3 [false,false,false,true,false,true,true],[1,8,9,-10,11,-12,-13]),
(.degree 3 [false,false,false,true,true,true,true],[1,8,9,-10,-11,-12,-13]),
(.degree 3 [false,false,true,false,false,false,true],[1,8,-9,10,11,12,-13]),
(.degree 3 [false,false,true,false,false,true,true],[1,8,-9,10,11,-12,-13]),
(.degree 3 [false,false,true,false,true,true,true],[1,8,-9,10,-11,-12,-13]),
(.degree 3 [false,false,true,true,false,false,true],[1,8,-9,-10,11,12,-13]),
(.degree 3 [false,false,true,true,false,true,true],[1,8,-9,-10,11,-12,-13]),
(.degree 3 [false,false,true,true,true,true,true],[1,8,-9,-10,-11,-12,-13]),
(.degree 3 [false,true,false,false,false,false,true],[1,-8,9,10,11,12,-13]),
(.degree 3 [false,true,false,false,false,true,true],[1,-8,9,10,11,-12,-13]),
(.degree 3 [false,true,false,false,true,true,true],[1,-8,9,10,-11,-12,-13]),
(.degree 3 [false,true,false,true,false,false,true],[1,-8,9,-10,11,12,-13]),
(.degree 3 [false,true,false,true,false,true,true],[1,-8,9,-10,11,-12,-13]),
(.degree 3 [false,true,false,true,true,true,true],[1,-8,9,-10,-11,-12,-13]),
(.degree 3 [false,true,true,false,false,false,true],[1,-8,-9,10,11,12,-13]),
(.degree 3 [false,true,true,false,false,true,true],[1,-8,-9,10,11,-12,-13]),
(.degree 3 [false,true,true,false,true,true,true],[1,-8,-9,10,-11,-12,-13]),
(.degree 3 [false,true,true,true,false,false,true],[1,-8,-9,-10,11,12,-13]),
(.degree 3 [false,true,true,true,false,true,true],[1,-8,-9,-10,11,-12,-13]),
(.degree 3 [false,true,true,true,true,true,true],[1,-8,-9,-10,-11,-12,-13]),
(.degree 4 [false,false,false,false,false,false,false],[2,8,14,15,16,17,18]),
(.degree 4 [false,false,false,false,false,false,true],[2,8,14,15,16,17,-18]),
(.degree 4 [false,false,false,false,false,true,false],[2,8,14,15,16,-17,18]),
(.degree 4 [false,false,false,false,false,true,true],[2,8,14,15,16,-17,-18]),
(.degree 4 [false,false,false,false,true,false,false],[2,8,14,15,-16,17,18]),
(.degree 4 [false,false,false,false,true,false,true],[2,8,14,15,-16,17,-18]),
(.degree 4 [false,false,false,false,true,true,false],[2,8,14,15,-16,-17,18]),
(.degree 4 [false,false,false,true,false,false,false],[2,8,14,-15,16,17,18]),
(.degree 4 [false,false,false,true,false,false,true],[2,8,14,-15,16,17,-18]),
(.degree 4 [false,false,false,true,false,true,false],[2,8,14,-15,16,-17,18]),
(.degree 4 [false,false,false,true,true,false,false],[2,8,14,-15,-16,17,18]),
(.degree 4 [false,false,true,false,false,false,false],[2,8,-14,15,16,17,18]),
(.degree 4 [false,false,true,false,false,false,true],[2,8,-14,15,16,17,-18]),
(.degree 4 [false,false,true,false,false,true,false],[2,8,-14,15,16,-17,18]),
(.degree 4 [false,false,true,false,true,false,false],[2,8,-14,15,-16,17,18]),
(.degree 4 [false,false,true,true,false,false,false],[2,8,-14,-15,16,17,18]),
(.degree 4 [true,true,false,true,true,true,false],[-2,-8,14,-15,-16,-17,18]),
(.degree 4 [true,true,true,false,true,true,false],[-2,-8,-14,15,-16,-17,18]),
(.degree 4 [true,true,true,true,false,false,true],[-2,-8,-14,-15,16,17,-18]),
(.degree 5 [false,false,false,false,false,false,false],[3,9,14,19,20,21,22]),
(.degree 5 [false,false,false,false,false,true,false],[3,9,14,19,20,-21,22]),
(.degree 5 [false,false,false,false,true,false,false],[3,9,14,19,-20,21,22]),
(.degree 5 [false,false,false,false,true,false,true],[3,9,14,19,-20,21,-22]),
(.degree 5 [false,false,false,false,true,true,false],[3,9,14,19,-20,-21,22]),
(.degree 5 [false,false,false,true,false,false,false],[3,9,14,-19,20,21,22]),
(.degree 5 [false,false,false,true,false,false,true],[3,9,14,-19,20,21,-22]),
(.degree 5 [false,false,false,true,false,true,false],[3,9,14,-19,20,-21,22]),
(.degree 5 [false,false,false,true,true,false,false],[3,9,14,-19,-20,21,22]),
(.degree 5 [false,false,true,false,false,false,false],[3,9,-14,19,20,21,22]),
(.degree 5 [false,false,true,false,false,true,false],[3,9,-14,19,20,-21,22]),
(.degree 5 [false,false,true,false,true,false,false],[3,9,-14,19,-20,21,22]),
(.degree 5 [false,false,true,true,false,false,false],[3,9,-14,-19,20,21,22]),
(.degree 5 [false,true,false,true,true,true,false],[3,-9,14,-19,-20,-21,22]),
(.degree 5 [true,false,false,true,true,true,false],[-3,9,14,-19,-20,-21,22]),
(.degree 5 [true,true,false,true,true,true,false],[-3,-9,14,-19,-20,-21,22]),
(.degree 6 [false,false,false,false,false,false,false],[4,10,15,19,23,24,25]),
(.degree 6 [false,false,false,false,false,false,true],[4,10,15,19,23,24,-25]),
(.degree 6 [false,false,false,false,false,true,false],[4,10,15,19,23,-24,25]),
(.degree 6 [false,false,false,false,true,false,false],[4,10,15,19,-23,24,25]),
(.degree 6 [false,false,false,false,true,false,true],[4,10,15,19,-23,24,-25]),
(.degree 6 [false,false,false,false,true,true,false],[4,10,15,19,-23,-24,25]),
(.degree 6 [false,false,false,true,false,false,false],[4,10,15,-19,23,24,25]),
(.degree 6 [false,false,false,true,false,false,true],[4,10,15,-19,23,24,-25]),
(.degree 6 [false,false,false,true,false,true,false],[4,10,15,-19,23,-24,25]),
(.degree 6 [false,false,false,true,true,false,false],[4,10,15,-19,-23,24,25]),
(.degree 6 [false,false,true,false,false,false,false],[4,10,-15,19,23,24,25]),
(.degree 6 [false,false,true,false,false,false,true],[4,10,-15,19,23,24,-25]),
(.degree 6 [false,false,true,false,false,true,false],[4,10,-15,19,23,-24,25]),
(.degree 6 [false,false,true,false,true,false,false],[4,10,-15,19,-23,24,25]),
(.degree 6 [false,false,true,true,false,false,false],[4,10,-15,-19,23,24,25]),
(.degree 6 [false,true,false,false,false,false,true],[4,-10,15,19,23,24,-25]),
(.degree 6 [false,true,false,true,true,true,false],[4,-10,15,-19,-23,-24,25]),
(.degree 6 [false,true,true,false,true,true,false],[4,-10,-15,19,-23,-24,25]),
(.degree 6 [false,true,true,true,false,false,true],[4,-10,-15,-19,23,24,-25]),
(.degree 6 [true,false,false,false,false,false,true],[-4,10,15,19,23,24,-25]),
(.degree 6 [true,false,false,true,true,true,false],[-4,10,15,-19,-23,-24,25]),
(.degree 6 [true,false,true,false,true,true,false],[-4,10,-15,19,-23,-24,25]),
(.degree 6 [true,false,true,true,false,false,true],[-4,10,-15,-19,23,24,-25]),
(.degree 6 [true,true,false,false,true,true,false],[-4,-10,15,19,-23,-24,25]),
(.degree 6 [true,true,false,true,false,false,true],[-4,-10,15,-19,23,24,-25]),
(.degree 6 [true,true,false,true,true,true,false],[-4,-10,15,-19,-23,-24,25]),
(.degree 6 [true,true,true,false,false,false,true],[-4,-10,-15,19,23,24,-25]),
(.degree 6 [true,true,true,false,true,true,false],[-4,-10,-15,19,-23,-24,25]),
(.degree 6 [true,true,true,true,false,false,true],[-4,-10,-15,-19,23,24,-25]),
(.degree 7 [false,false,false,false,false,false,false],[5,11,16,20,23,26,27]),
(.degree 7 [false,false,false,false,false,false,true],[5,11,16,20,23,26,-27]),
(.degree 7 [false,false,false,false,false,true,false],[5,11,16,20,23,-26,27]),
(.degree 7 [false,false,false,false,true,false,false],[5,11,16,20,-23,26,27]),
(.degree 7 [false,false,false,false,true,false,true],[5,11,16,20,-23,26,-27]),
(.degree 7 [false,false,false,false,true,true,false],[5,11,16,20,-23,-26,27]),
(.degree 7 [false,false,false,true,false,false,false],[5,11,16,-20,23,26,27]),
(.degree 7 [false,false,false,true,false,false,true],[5,11,16,-20,23,26,-27]),
(.degree 7 [false,false,false,true,false,true,false],[5,11,16,-20,23,-26,27]),
(.degree 7 [false,false,false,true,true,false,false],[5,11,16,-20,-23,26,27]),
(.degree 7 [false,false,true,false,false,false,false],[5,11,-16,20,23,26,27]),
(.degree 7 [false,false,true,false,false,false,true],[5,11,-16,20,23,26,-27]),
(.degree 7 [false,false,true,false,false,true,false],[5,11,-16,20,23,-26,27]),
(.degree 7 [false,false,true,false,true,false,false],[5,11,-16,20,-23,26,27]),
(.degree 7 [false,false,true,true,false,false,false],[5,11,-16,-20,23,26,27]),
(.degree 7 [false,false,true,true,false,true,true],[5,11,-16,-20,23,-26,-27]),
(.degree 7 [false,true,false,false,false,false,true],[5,-11,16,20,23,26,-27]),
(.degree 7 [false,true,true,true,false,false,true],[5,-11,-16,-20,23,26,-27]),
(.degree 7 [true,false,false,false,false,false,true],[-5,11,16,20,23,26,-27]),
(.degree 7 [true,false,true,true,false,false,true],[-5,11,-16,-20,23,26,-27]),
(.degree 7 [true,true,false,true,false,false,true],[-5,-11,16,-20,23,26,-27]),
(.degree 7 [true,true,true,false,false,false,true],[-5,-11,-16,20,23,26,-27]),
(.degree 7 [true,true,true,true,false,false,true],[-5,-11,-16,-20,23,26,-27]),
(.degree 8 [false,false,false,false,false,false,false],[6,12,17,21,24,26,28]),
(.degree 8 [false,false,false,false,false,false,true],[6,12,17,21,24,26,-28]),
(.degree 8 [false,false,false,false,false,true,false],[6,12,17,21,24,-26,28]),
(.degree 8 [false,false,false,false,true,false,false],[6,12,17,21,-24,26,28]),
(.degree 8 [false,false,false,false,true,false,true],[6,12,17,21,-24,26,-28]),
(.degree 8 [false,false,false,false,true,true,false],[6,12,17,21,-24,-26,28]),
(.degree 8 [false,false,false,true,false,false,false],[6,12,17,-21,24,26,28]),
(.degree 8 [false,false,false,true,false,false,true],[6,12,17,-21,24,26,-28]),
(.degree 8 [false,false,false,true,false,true,false],[6,12,17,-21,24,-26,28]),
(.degree 8 [false,false,false,true,true,false,false],[6,12,17,-21,-24,26,28]),
(.degree 8 [false,false,true,false,false,false,false],[6,12,-17,21,24,26,28]),
(.degree 8 [false,false,true,false,false,false,true],[6,12,-17,21,24,26,-28]),
(.degree 8 [false,false,true,false,false,true,false],[6,12,-17,21,24,-26,28]),
(.degree 8 [false,false,true,false,true,false,false],[6,12,-17,21,-24,26,28]),
(.degree 8 [false,false,true,false,true,true,true],[6,12,-17,21,-24,-26,-28]),
(.degree 8 [false,false,true,true,false,false,false],[6,12,-17,-21,24,26,28]),
(.degree 8 [false,true,false,false,false,false,true],[6,-12,17,21,24,26,-28]),
(.degree 8 [false,true,true,true,false,false,true],[6,-12,-17,-21,24,26,-28]),
(.degree 8 [true,false,false,false,false,false,false],[-6,12,17,21,24,26,28]),
(.degree 8 [true,false,false,false,false,false,true],[-6,12,17,21,24,26,-28]),
(.degree 8 [true,false,false,false,false,true,false],[-6,12,17,21,24,-26,28]),
(.degree 8 [true,false,false,false,true,true,true],[-6,12,17,21,-24,-26,-28]),
(.degree 8 [true,false,false,true,false,false,false],[-6,12,17,-21,24,26,28]),
(.degree 8 [true,false,true,false,true,false,true],[-6,12,-17,21,-24,26,-28]),
(.degree 8 [true,false,true,false,true,true,false],[-6,12,-17,21,-24,-26,28]),
(.degree 8 [true,false,true,false,true,true,true],[-6,12,-17,21,-24,-26,-28]),
(.degree 8 [true,false,true,true,false,false,true],[-6,12,-17,-21,24,26,-28]),
(.degree 8 [true,false,true,true,true,false,false],[-6,12,-17,-21,-24,26,28]),
(.degree 8 [true,true,false,true,false,false,true],[-6,-12,17,-21,24,26,-28]),
(.degree 8 [true,true,true,false,false,false,true],[-6,-12,-17,21,24,26,-28]),
(.degree 8 [true,true,true,true,false,false,true],[-6,-12,-17,-21,24,26,-28]),
(.degree 9 [false,false,false,false,false,true,true],[7,13,18,22,25,-27,-28]),
(.degree 9 [false,false,false,true,true,true,true],[7,13,18,-22,-25,-27,-28]),
(.degree 9 [false,false,true,false,true,true,true],[7,13,-18,22,-25,-27,-28]),
(.degree 9 [false,false,true,true,false,true,true],[7,13,-18,-22,25,-27,-28]),
(.degree 9 [false,false,true,true,true,true,true],[7,13,-18,-22,-25,-27,-28]),
(.degree 9 [false,true,false,false,false,true,false],[7,-13,18,22,25,-27,28]),
(.degree 9 [false,true,false,false,true,false,false],[7,-13,18,22,-25,27,28]),
(.degree 9 [false,true,false,false,true,true,true],[7,-13,18,22,-25,-27,-28]),
(.degree 9 [false,true,false,true,false,true,true],[7,-13,18,-22,25,-27,-28]),
(.degree 9 [false,true,false,true,true,false,true],[7,-13,18,-22,-25,27,-28]),
(.degree 9 [false,true,false,true,true,true,false],[7,-13,18,-22,-25,-27,28]),
(.degree 9 [false,true,false,true,true,true,true],[7,-13,18,-22,-25,-27,-28]),
(.degree 9 [false,true,true,false,false,true,true],[7,-13,-18,22,25,-27,-28]),
(.degree 9 [false,true,true,false,true,false,true],[7,-13,-18,22,-25,27,-28]),
(.degree 9 [false,true,true,false,true,true,true],[7,-13,-18,22,-25,-27,-28]),
(.degree 9 [false,true,true,true,false,true,false],[7,-13,-18,-22,25,-27,28]),
(.degree 9 [false,true,true,true,false,true,true],[7,-13,-18,-22,25,-27,-28]),
(.degree 9 [false,true,true,true,true,false,false],[7,-13,-18,-22,-25,27,28]),
(.degree 9 [false,true,true,true,true,false,true],[7,-13,-18,-22,-25,27,-28]),
(.degree 9 [false,true,true,true,true,true,true],[7,-13,-18,-22,-25,-27,-28]),
(.degree 9 [true,false,false,false,true,true,true],[-7,13,18,22,-25,-27,-28]),
(.degree 9 [true,false,false,true,false,true,true],[-7,13,18,-22,25,-27,-28]),
(.degree 9 [true,false,false,true,true,true,true],[-7,13,18,-22,-25,-27,-28]),
(.degree 9 [true,false,true,false,false,true,true],[-7,13,-18,22,25,-27,-28]),
(.degree 9 [true,false,true,false,true,true,true],[-7,13,-18,22,-25,-27,-28]),
(.degree 9 [true,false,true,true,false,true,true],[-7,13,-18,-22,25,-27,-28]),
(.degree 9 [true,false,true,true,true,true,true],[-7,13,-18,-22,-25,-27,-28]),
(.degree 9 [true,true,false,false,false,true,true],[-7,-13,18,22,25,-27,-28]),
(.degree 9 [true,true,false,false,true,false,true],[-7,-13,18,22,-25,27,-28]),
(.degree 9 [true,true,false,false,true,true,true],[-7,-13,18,22,-25,-27,-28]),
(.degree 9 [true,true,false,true,false,true,true],[-7,-13,18,-22,25,-27,-28]),
(.degree 9 [true,true,false,true,true,false,true],[-7,-13,18,-22,-25,27,-28]),
(.degree 9 [true,true,false,true,true,true,false],[-7,-13,18,-22,-25,-27,28]),
(.degree 9 [true,true,false,true,true,true,true],[-7,-13,18,-22,-25,-27,-28]),
(.degree 9 [true,true,true,false,false,true,false],[-7,-13,-18,22,25,-27,28]),
(.degree 9 [true,true,true,false,false,true,true],[-7,-13,-18,22,25,-27,-28]),
(.degree 9 [true,true,true,false,true,false,false],[-7,-13,-18,22,-25,27,28]),
(.degree 9 [true,true,true,false,true,false,true],[-7,-13,-18,22,-25,27,-28]),
(.degree 9 [true,true,true,false,true,true,false],[-7,-13,-18,22,-25,-27,28]),
(.degree 9 [true,true,true,false,true,true,true],[-7,-13,-18,22,-25,-27,-28]),
(.degree 9 [true,true,true,true,false,false,true],[-7,-13,-18,-22,25,27,-28]),
(.degree 9 [true,true,true,true,false,true,false],[-7,-13,-18,-22,25,-27,28]),
(.degree 9 [true,true,true,true,false,true,true],[-7,-13,-18,-22,25,-27,-28]),
(.degree 9 [true,true,true,true,true,false,false],[-7,-13,-18,-22,-25,27,28]),
(.degree 9 [true,true,true,true,true,false,true],[-7,-13,-18,-22,-25,27,-28]),
(.degree 9 [true,true,true,true,true,true,false],[-7,-13,-18,-22,-25,-27,28]),
(.degree 9 [true,true,true,true,true,true,true],[-7,-13,-18,-22,-25,-27,-28]),
(.triangle 2 4 8,[-2,-6,-17]),
(.triangle 2 6 8,[-4,-6,-24]),
(.triangle 2 7 8,[-5,-6,-26]),
(.triangle 2 7 9,[-5,-7,-27]),
(.triangle 2 8 9,[-6,-7,-28]),
(.triangle 3 6 8,[-10,-12,-24]),
(.triangle 3 7 9,[-11,-13,-27]),
(.triangle 3 8 9,[-12,-13,-28]),
(.triangle 4 5 6,[-14,-15,-19]),
(.triangle 4 5 7,[-14,-16,-20]),
(.triangle 4 5 8,[-14,-17,-21]),
(.triangle 4 5 9,[-14,-18,-22]),
(.triangle 4 6 7,[-15,-16,-23]),
(.triangle 4 6 8,[-15,-17,-24]),
(.triangle 4 6 9,[-15,-18,-25]),
(.triangle 4 7 8,[-16,-17,-26]),
(.triangle 4 7 9,[-16,-18,-27]),
(.triangle 4 8 9,[-17,-18,-28]),
(.triangle 5 6 7,[-19,-20,-23]),
(.triangle 5 6 8,[-19,-21,-24]),
(.triangle 5 6 9,[-19,-22,-25]),
(.triangle 5 7 8,[-20,-21,-26]),
(.triangle 5 7 9,[-20,-22,-27]),
(.triangle 5 8 9,[-21,-22,-28]),
(.triangle 6 7 8,[-23,-24,-26]),
(.triangle 6 7 9,[-23,-25,-27]),
(.triangle 6 8 9,[-24,-25,-28]),
(.triangle 7 8 9,[-26,-27,-28]),
(.star 0 2 3,[-1]),
(.sorted 4 5 [false,true] [false,false],[2,-8,3,9]),
(.sorted 4 5 [false,true] [true,false],[2,-8,-3,9]),
(.sorted 4 5 [true,false] [false,false],[-2,8,3,9]),
(.sorted 4 5 [true,true] [false,false],[-2,-8,3,9]),
(.sorted 4 5 [true,true] [true,false],[-2,-8,-3,9]),
(.sorted 5 6 [false,true] [false,false],[3,-9,4,10]),
(.sorted 5 6 [false,true] [true,false],[3,-9,-4,10]),
(.sorted 5 6 [true,false] [false,false],[-3,9,4,10]),
(.sorted 5 6 [true,true] [false,false],[-3,-9,4,10]),
(.sorted 5 6 [true,true] [true,false],[-3,-9,-4,10]),
(.sorted 6 7 [false,true] [false,false],[4,-10,5,11]),
(.sorted 6 7 [false,true] [true,false],[4,-10,-5,11]),
(.sorted 6 7 [true,false] [false,false],[-4,10,5,11]),
(.sorted 6 7 [true,true] [false,false],[-4,-10,5,11]),
(.sorted 6 7 [true,true] [true,false],[-4,-10,-5,11]),
(.sorted 7 8 [false,true] [false,false],[5,-11,6,12]),
(.sorted 7 8 [false,true] [true,false],[5,-11,-6,12]),
(.sorted 7 8 [true,false] [false,false],[-5,11,6,12]),
(.sorted 7 8 [true,true] [false,false],[-5,-11,6,12]),
(.sorted 7 8 [true,true] [true,false],[-5,-11,-6,12]),
(.sorted 8 9 [false,true] [false,false],[6,-12,7,13]),
(.sorted 8 9 [false,true] [true,false],[6,-12,-7,13]),
(.sorted 8 9 [true,false] [false,false],[-6,12,7,13]),
(.sorted 8 9 [true,true] [false,false],[-6,-12,7,13]),
(.sorted 8 9 [true,true] [true,false],[-6,-12,-7,13]),
(.excluded 0 ![0,1,2,3,6,7,8,9,4,5,10],[1,2,3,4,5,-6,7,8,9,10,11,12,-13,14,-15,-16,-17,18,-19,-20,-21,22,23,24,-25,26,-27,28]),
(.excluded 0 ![0,1,2,3,6,8,7,9,4,5,10],[1,2,3,4,5,-6,7,8,9,10,11,12,-13,-14,15,-16,-17,18,-19,20,21,-22,-23,-24,25,26,-27,28]),
(.excluded 0 ![0,1,2,3,6,8,9,7,4,5,10],[1,2,3,4,5,-6,7,8,9,10,11,12,-13,-14,-15,16,-17,18,19,-20,21,-22,-23,24,-25,-26,27,28]),
(.excluded 0 ![0,1,2,3,8,6,7,9,4,5,10],[1,2,3,4,5,-6,7,8,9,10,11,12,-13,-14,-15,16,17,-18,19,-20,-21,22,-23,-24,25,26,-27,28]),
(.excluded 0 ![0,1,2,3,8,6,9,7,4,5,10],[1,2,3,4,5,-6,7,8,9,10,11,12,-13,-14,15,-16,17,-18,-19,20,-21,22,-23,24,-25,-26,27,28]),
(.excluded 0 ![0,1,2,3,8,9,6,7,4,5,10],[1,2,3,4,5,-6,7,8,9,10,11,12,-13,14,-15,-16,17,-18,-19,-20,21,-22,23,-24,25,-26,27,28])
]
private def rows : Array (List Int × List ℕ) := #[
([2,3,4,5,-6,7,8,9,10,11,12,-13,14,-15,-16,-17,18,-19,-20,-21,22,23,24,-25,26,-27,28],[228,254]),
([2,3,4,5,-6,7,8,9,10,11,12,-13,-14,15,-16,-17,18,-19,20,21,-22,-23,-24,25,26,-27,28],[228,255]),
([2,3,4,5,-6,7,8,9,10,11,12,-13,-14,-15,16,-17,18,19,-20,21,-22,-23,24,-25,-26,27,28],[228,256]),
([2,3,4,5,-6,7,8,9,10,11,12,-13,-14,-15,16,17,-18,19,-20,-21,22,-23,-24,25,26,-27,28],[228,257]),
([2,3,4,5,-6,7,8,9,10,11,12,-13,-14,15,-16,17,-18,-19,20,-21,22,-23,24,-25,-26,27,28],[228,258]),
([2,3,4,5,-6,7,8,9,10,11,12,-13,14,-15,-16,17,-18,-19,-20,21,-22,23,-24,25,-26,27,28],[228,259]),
([-13,-18,-28,-22,-25,-27],[172,199]),
([13,-18,-28,-22,-25,-27],[157,179]),
([-18,-22,-28,-27,-25],[266,267]),
([13,18,-28,-22,-25,-27],[154,175]),
([-13,18,-28,-22,-25,-27],[164,186]),
([18,-22,-28,-27,-25],[269,270]),
([-22,-25,-28,-27],[268,271]),
([-13,18,-28,22,-25,-27],[160,182]),
([12,17,-28,21,24,26],[141,123]),
([17,21,7,13,24,26,-28],[274,138,252]),
([-12,21,7,13,24,26,-28],[275,151,249]),
([21,7,-28,13,24,26],[275,276,251,133]),
([11,16,-27,20,23,26],[117,100]),
([16,20,6,12,23,26,-27],[278,115,247]),
([-11,20,6,12,23,26,-27],[279,120,244]),
([20,6,-27,12,23,26],[279,280,246,110]),
([10,15,-25,23,19,24],[89,71]),
([15,19,5,11,24,23,-25],[282,85,242]),
([-10,19,5,11,24,23,-25],[283,96,239]),
([19,5,-25,11,24,23],[283,284,241,81]),
([9,4,10,-15,-19,5,11,-16,-20,6,12,-17,-21,7,13,18,22],[228,210,68,11,0,51]),
([-9,-19,14,22,-20,-21],[67,69]),
([10,-15,5,11,-16,-20,6,12,-17,-21,7,13,18,22,24,23,-25],[210,285,287,92,286]),
([-10,-15,-25,-19,23,24],[88,98]),
([-15,5,11,-16,-20,6,12,-17,-21,7,13,18,22,24,23,-25],[285,288,289]),
([-10,15,5,11,24,23,-25],[285,94,239]),
([11,-16,6,12,-17,-21,7,13,18,22,24,-25,26,-27],[225,281,118,285,290,291,241,77]),
([-11,-16,-27,-20,23,26],[116,121]),
([-16,6,12,-17,-21,7,13,18,22,24,-25,26,-27],[225,281,292,293]),
([-11,16,6,12,23,26,-27],[281,119,244]),
([12,-17,18,-25,-27,-28],[227,226,272,273,173,277,225,148,281,294,295,246,106]),
([-12,-17,-28,-21,24,26],[139,152]),
([-17,18,-25,-27,-28],[227,226,272,273,173,277,296,297]),
([-12,17,7,13,24,26,-28],[277,150,249]),
([18,-25,-27,-28],[272,226,227,273,173,277,298,299,251,129]),
([7,-18,-28,22,-25,-27],[155,167]),
([-7,-18,-28,22,-25,-27],[177,192]),
([-18,22,-28,-27,-25],[301,302]),
([-25,-27,-28],[272,300,303]),
([-7,22,-18,-28,25,-27],[176,188]),
([24,12,13,7,17,26,-28],[251,277,129]),
([23,6,12,16,26,-27],[281,295,246,106]),
([10,15,5,11,-23,19,-24,25],[241,75]),
([15,5,25,11,-23,19,-24],[308,93,239]),
([-10,-15,25,19,-23,-24],[87,97]),
([9,4,10,-15,-20,11,19,-21,12,13,7,22,17,16,-18],[228,251,246,236,11,58,0,53]),
([-9,4,10],[234,237]),
([4,10,-18,-15,-20,11,19,-21,12,13,7,22,17,16],[311,312]),
([11,-21,-24,12,13,7,22,17,-18,25,26,-27],[216,251,307,219,246,103,309,310,91,313]),
([-11,6,12],[244,247]),
([12,22,-18,-27,-28],[304,305,165,217,227,251,306,126,314,315]),
([-12,13,7],[249,252]),
([7,22,-18,-28,25,-27],[165,316,317]),
([22,-18,-27,-28,25],[305,318]),
([7,-18,-28,-22,25,-27],[156,169]),
([-7,-18,-28,-22,25,-27],[178,195]),
([-18,-22,-28,-27,25],[320,321]),
([-18,25,-27,-28],[319,322]),
([-7,-22,18,-28,25,-27],[174,183]),
([10,-16,-17,-23,-24,13,7,21,20,-22,18,25],[228,317,251,315,246,213,309,90,312,236,11,0,60,52]),
([-10,15,25,-19,-23,-24],[86,95]),
([-22,-27,-28],[304,323,227,222,223,324,161,277,317,251,315,281,126,246,213,103,309,325,326]),
([-13,11,9,-10,12],[228,14,26]),
([-13,9,12,-10,-27],[206,328]),
([5,11,-10],[242,239]),
([-7,12,-10,-27,-28],[203,204,315,330]),
([-9,-13,-10,11,12],[228,20,32]),
([-10,-24,-27,-28],[327,304,323,205,331,153,206,329,332]),
([-9,-13,10,11,12],[228,17,29]),
([3,4,7,-5,-6],[228,9,2]),
([-5,9,7,12,11,10,-24],[246,201,236,335]),
([15,19,5,11,10,-24,25],[241,309,72]),
([16,-15,2,8,18,17],[42,50]),
([19,2,5,8,11,10,-24,18,25],[241,337,213,82,212,338]),
([-15,17,-19,2,8,18],[208,338,45]),
([20,3,22,9,-19,21],[59,66]),
([-13,11,-24,-27,-28],[228,333,327,304,323,227,207,180,334,23,336,241,236,231,0,339,219,145,340,78,218,341]),
([11,-24,-27,-28],[228,333,327,304,323,342,153,203,204,241,250,312,236,11,8,229]),
([-11,-27,-28],[327,304,323,206,153,204,315,250]),
([-12,-27,-28],[327,304,323,207,153,204,250]),
([13,-27,-28],[228,345,344,327,304,323,153,203,204,331,241,312,236,11,8,229]),
([6,7,-13,12,11],[228,246,330,241,334,236,23,231,0]),
([23,-19,4,25,10,24],[84,76]),
([-19,5,10,24,11,25,26,-27],[241,348,218,79,103,212]),
([-15,4,25,10,19,24],[83,80]),
([15,4,25,10,19,24],[73,70]),
([4,19,25,10,24],[350,351]),
([5,10,24,11,25,26,-27],[241,349,352]),
([3,-5,8,9,-6,7],[228,231,335,4]),
([-3,-5,7,-6,-4],[228,10,6]),
([9,7,-13,12,24,11,25,26,-27],[228,347,329,23,353,354,236,355]),
([-9,12,-13,11],[334,332]),
([7,-27,-13,12,24,11,25,26],[356,357]),
([-27,-28],[227,304,323,327,344,343,345,346,180,358]),
([20,5,27,11,-23,26],[102,112]),
([5,26,24,25,10,11,27],[241,352,348,218,360]),
([-5,-6,7,8,10,9],[354,236,355]),
([24,5,25,10,11,27],[241,361,352,348,218,79,104,212]),
([20,23,5,11,27,-26],[101,111]),
([21,-26,-28,12,-24,-6],[143,147]),
([-26,-24,5,-6,11,12,-28],[359,224,364,221,365]),
([-20,23,5,11,27,26],[105,113]),
([20,23,11,5,27,26],[99,109]),
([23,26,5,11,27],[367,368]),
([7,25,11,-13,12,-28],[228,357,328,23,359,347,362,363,366,369,360,218,108,337,212]),
([26,5,25,10,11,27],[363,369,360,218,108,337,212]),
([19,23,-24,5,25,10,11],[241,337,82]),
([25,11,-13,12,-28],[228,357,328,23,359,370,204,246,241,363,236,8,371,224,364,221,107,136,209,372,78,62,340,193]),
([18,-7,-13,-28,-25,27],[181,184]),
([-18,-7,-13,-28,-25,27],[190,197]),
([-7,-25,-13,-28,27],[374,375]),
([-18,7,-13,-28,-25,27],[166,171]),
([19,21,3,9,22,-20],[56,65]),
([-20,-23,3,-26,22,9],[218,221,378]),
([-16,15,2,8,18,17],[49,39]),
([-23,3,5,-26,22,18,8,9,11,27],[231,379,104,212,215,380]),
([5,-26,22,18,24,-25,8,10,9,11,27],[241,236,381,364,285,221,107,62,209]),
([11,-13,12,-28],[228,359,357,328,23,373,226,376,347,377,162,362,241,382,369,360,218,108,74,212]),
([-11,-6,12],[248,245]),
([-11,12],[315,384]),
([-6,12,-28],[385,383,204,251]),
([-8,3,9],[229,232]),
([11,12,-28],[228,383,386,246,330,241,312,236,11,387]),
([12,-28],[385,388]),
([-12,-28],[207,317,204,250]),
([-28],[389,390]),
([13,6,-12],[317,250]),
([-8,9,-13,11,-12],[228,24,27]),
([8,9,-13,11,-12],[228,12,15]),
([9,11,-13,-12],[393,394]),
([8,-9,-13,11,-12],[228,18,21]),
([-8,-9,-13,11,-12],[228,30,33]),
([-9,11,-13,-12],[396,397]),
([11,-13,-12],[395,398]),
([-8,-9,-13,-11,-12],[228,31,34]),
([8,-9,-13,-11,-12],[228,19,22]),
([-9,-13,-12,-11],[400,401]),
([8,-13,-12,-11,9],[228,13,16]),
([-8,-13,9,-11,-12],[228,25,28]),
([-13,9,-12,-11],[403,404]),
([-13,-11,-12],[402,405]),
([-13,-12],[399,406]),
([13,-12],[317,392,253]),
([-12],[407,408]),
([-11],[409,385]),
([-8,-3,9],[230,233]),
([-8,9],[387,411]),
([-5,-10],[410,240,243]),
([-10],[410,330,413]),
([9,13],[414,410,409,228,412,11]),
([-9,-4],[414,238,235]),
([-9],[414,416,312]),
([-8],[417,412]),
([13],[417,415]),
([-5,4],[414,418,417,409,410,228,236,231,246,335,3]),
([25,27,-6,4],[228,391,419,409,410,414,417,418,420,236,231,1,363,371,224,364,372,221,107,78,146,209,340,62,265]),
([-20,-16,22,15,-18,27,4],[414,418,410,417,420,236,231,209,40,215,369,218,378,58]),
([26,20,27,5],[410,369,360]),
([-16,-18,27,-6,4],[228,391,419,409,410,414,417,418,421,420,236,231,1,170,214,422,423,215,364,40,224,74,142,264]),
([20,-26,5,16,27],[410,104,364]),
([20,16,27,5],[423,425]),
([-26,16,22,27,4],[414,417,410,420,426,236,379,107]),
([-18,27,-6,4],[228,418,417,414,391,419,410,421,420,236,231,1,170,424,426,427,369,108]),
([26,16,27,5],[410,426,369,108]),
([16,27,-6,4],[228,391,419,409,410,414,417,418,421,420,236,231,1,428,159,220,426,429,221,107,57,224,74,142,262]),
([-20,-16,19,-22,18,27,4],[414,417,410,418,420,236,231,209,57,221,369,212,380,41]),
([27,-6,4],[228,417,414,391,419,410,418,420,236,231,1,421,428,159,220,430,431,423,215,364,380,212]),
([25,19,18,4],[417,414,410,418,420,236,231,352,339]),
([22,-14,3,20,19],[417,63,64]),
([17,20,-16,-6,4],[228,417,414,418,391,419,432,216,420,236,231,1,380,340,45,433,163,434]),
([20,-16,-6,4],[228,391,419,409,410,414,417,418,432,216,420,236,231,1,435,215,110,225,212,358,158,433,41,149,261]),
([-19,-16,-6,4],[228,391,419,409,410,414,417,418,432,436,420,216,236,231,1,222,158,225,114,209,62,219,144,77,260]),
([-16,-6,4],[414,417,432,236,436,222,209,437,378,58]),
([-20,19,22,-6,4],[228,391,419,409,410,414,417,418,438,432,420,236,231,1,378,221,58,106,210,225,144,158,309,263]),
([14,19,3,22,20],[417,54,55]),
([20,19,3,22],[434,440]),
([19,22,-6,4],[417,414,236,439,441]),
([15,17,2,-14,16],[418,46,47]),
([20,-19,22,16,3],[418,417,231,341,61,208,210,443]),
([22,-6,4],[418,410,417,391,409,414,438,432,420,236,231,442,444,218,106,221,62,208,443,146,348,77]),
([-14,-6,4],[228,417,414,391,419,418,445,438,432,420,236,231,1,211,163,433,208,443,48]),
([-17,15,2,16,14],[418,38,37]),
([17,15,14,16,2],[418,36,35]),
([15,14,2,16],[447,448]),
([17,14,16,2],[418,449,338,43]),
([-6,5,2,3,4],[419,391,418,228,1,432,438,445,446,449,450,44,214,168]),
([25,-27,-7,-18],[419,391,187,194]),
([16,14,4],[417,419,409,418,410,414,236,231,420,451,347,449,450,44,213,214,363,452]),
([25,27,-16,4],[418,417,414,410,391,409,236,231,420,451,363,371,224,215,364,127,221]),
([-25,27,-7,-18],[419,391,189,196]),
([-18,-16,4],[418,417,414,419,409,410,236,231,420,451,347,216,454,455]),
([17,18,-16,14,2],[418,380,45]),
([24,26,6,-17],[409,391,132,137]),
([14,4],[417,414,418,236,231,420,451,453,456,457,215,41,213,458]),
([24,21,-17,6],[391,409,458,134]),
([-17,4],[417,414,410,409,418,391,419,459,236,231,420,451,347,210,460,213,135,215,48,211,427,452,191]),
([-22,-27,-7,-25],[419,391,185,198]),
([-26,-24,4],[418,417,419,391,409,414,410,461,236,231,420,451,347,127,224,219,221,372,441,364,462]),
([26,-24,6,17],[409,391,125,131]),
([-24,4],[418,417,414,461,236,231,420,451,463,464]),
([26,24,6,17],[409,391,128,122]),
([-26,24,6,17],[409,391,124,130]),
([24,17,6],[466,467]),
([5,4,2,3],[451,461,465,468]),
([4],[414,417,418,236,231,420,469]),
([5],[470,414,410,241]),
([6],[471,410,409,246]),
([7],[472,471,418,414,417,362]),
([-26],[472,471,202]),
([-24],[472,470,201]),
([17],[391,475,474,472,409,140,144]),
([-2],[476,472,200]),
([-3],[477,228,470,471,472,473,7]),
([],[478,477,228,470,471,472,473,5])
]

private def origin (i : ℕ) : Origin := initial[i]!.1
private def raw (i : ℕ) : List (Literal Atom) := initial[i]!.2.map lit

private def P : RupLite.Program Atom :=
  ⟨260,raw,(fun i=>⟨rows[i]!.1.map lit,rows[i]!.2⟩),220⟩

private theorem ins0 : ∀ i : Fin 16,(origin (0+i.val)).Valid 2 ∧ raw (0+i.val)=(origin (0+i.val)).clause 2 := by decide +kernel
private theorem ins1 : ∀ i : Fin 16,(origin (16+i.val)).Valid 2 ∧ raw (16+i.val)=(origin (16+i.val)).clause 2 := by decide +kernel
private theorem ins2 : ∀ i : Fin 16,(origin (32+i.val)).Valid 2 ∧ raw (32+i.val)=(origin (32+i.val)).clause 2 := by decide +kernel
private theorem ins3 : ∀ i : Fin 16,(origin (48+i.val)).Valid 2 ∧ raw (48+i.val)=(origin (48+i.val)).clause 2 := by decide +kernel
private theorem ins4 : ∀ i : Fin 16,(origin (64+i.val)).Valid 2 ∧ raw (64+i.val)=(origin (64+i.val)).clause 2 := by decide +kernel
private theorem ins5 : ∀ i : Fin 16,(origin (80+i.val)).Valid 2 ∧ raw (80+i.val)=(origin (80+i.val)).clause 2 := by decide +kernel
private theorem ins6 : ∀ i : Fin 16,(origin (96+i.val)).Valid 2 ∧ raw (96+i.val)=(origin (96+i.val)).clause 2 := by decide +kernel
private theorem ins7 : ∀ i : Fin 16,(origin (112+i.val)).Valid 2 ∧ raw (112+i.val)=(origin (112+i.val)).clause 2 := by decide +kernel
private theorem ins8 : ∀ i : Fin 16,(origin (128+i.val)).Valid 2 ∧ raw (128+i.val)=(origin (128+i.val)).clause 2 := by decide +kernel
private theorem ins9 : ∀ i : Fin 16,(origin (144+i.val)).Valid 2 ∧ raw (144+i.val)=(origin (144+i.val)).clause 2 := by decide +kernel
private theorem ins10 : ∀ i : Fin 16,(origin (160+i.val)).Valid 2 ∧ raw (160+i.val)=(origin (160+i.val)).clause 2 := by decide +kernel
private theorem ins11 : ∀ i : Fin 16,(origin (176+i.val)).Valid 2 ∧ raw (176+i.val)=(origin (176+i.val)).clause 2 := by decide +kernel
private theorem ins12 : ∀ i : Fin 16,(origin (192+i.val)).Valid 2 ∧ raw (192+i.val)=(origin (192+i.val)).clause 2 := by decide +kernel
private theorem ins13 : ∀ i : Fin 16,(origin (208+i.val)).Valid 2 ∧ raw (208+i.val)=(origin (208+i.val)).clause 2 := by decide +kernel
private theorem ins14 : ∀ i : Fin 16,(origin (224+i.val)).Valid 2 ∧ raw (224+i.val)=(origin (224+i.val)).clause 2 := by decide +kernel
private theorem ins15 : ∀ i : Fin 16,(origin (240+i.val)).Valid 2 ∧ raw (240+i.val)=(origin (240+i.val)).clause 2 := by decide +kernel
private theorem ins16 : ∀ i : Fin 4,(origin (256+i.val)).Valid 2 ∧ raw (256+i.val)=(origin (256+i.val)).clause 2 := by decide +kernel

private theorem ins_all (i : ℕ) (hi : i<260) : (origin i).Valid 2 ∧ raw i=(origin i).clause 2 := by
  have B (b : Fin 17) (r : Fin 16) (h : b.val*16+r.val<260) :
      (origin (b.val*16+r.val)).Valid 2 ∧ raw (b.val*16+r.val)=(origin (b.val*16+r.val)).clause 2 := by
    fin_cases b
    · exact ins0 r
    · exact ins1 r
    · exact ins2 r
    · exact ins3 r
    · exact ins4 r
    · exact ins5 r
    · exact ins6 r
    · exact ins7 r
    · exact ins8 r
    · exact ins9 r
    · exact ins10 r
    · exact ins11 r
    · exact ins12 r
    · exact ins13 r
    · exact ins14 r
    · exact ins15 r
    · have h' : r.val<4 := by change 256+r.val<260 at h; omega
      exact ins16 ⟨r.val,h'⟩
  let b : Fin 17 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ hi)

private theorem steps0 : ∀ i : Fin 16,RupLite.checks P (0+i.val)=true := by decide +kernel
private theorem steps1 : ∀ i : Fin 16,RupLite.checks P (16+i.val)=true := by decide +kernel
private theorem steps2 : ∀ i : Fin 16,RupLite.checks P (32+i.val)=true := by decide +kernel
private theorem steps3 : ∀ i : Fin 16,RupLite.checks P (48+i.val)=true := by decide +kernel
private theorem steps4 : ∀ i : Fin 16,RupLite.checks P (64+i.val)=true := by decide +kernel
private theorem steps5 : ∀ i : Fin 16,RupLite.checks P (80+i.val)=true := by decide +kernel
private theorem steps6 : ∀ i : Fin 16,RupLite.checks P (96+i.val)=true := by decide +kernel
private theorem steps7 : ∀ i : Fin 16,RupLite.checks P (112+i.val)=true := by decide +kernel
private theorem steps8 : ∀ i : Fin 16,RupLite.checks P (128+i.val)=true := by decide +kernel
private theorem steps9 : ∀ i : Fin 16,RupLite.checks P (144+i.val)=true := by decide +kernel
private theorem steps10 : ∀ i : Fin 16,RupLite.checks P (160+i.val)=true := by decide +kernel
private theorem steps11 : ∀ i : Fin 16,RupLite.checks P (176+i.val)=true := by decide +kernel
private theorem steps12 : ∀ i : Fin 16,RupLite.checks P (192+i.val)=true := by decide +kernel
private theorem steps13 : ∀ i : Fin 12,RupLite.checks P (208+i.val)=true := by decide +kernel

private theorem steps_all (i : ℕ) (hi : i<220) : RupLite.checks P i=true := by
  have B (b : Fin 14) (r : Fin 16) (h : b.val*16+r.val<220) :
      RupLite.checks P (b.val*16+r.val)=true := by
    fin_cases b
    · exact steps0 r
    · exact steps1 r
    · exact steps2 r
    · exact steps3 r
    · exact steps4 r
    · exact steps5 r
    · exact steps6 r
    · exact steps7 r
    · exact steps8 r
    · exact steps9 r
    · exact steps10 r
    · exact steps11 r
    · exact steps12 r
    · have h' : r.val<12 := by change 208+r.val<220 at h; omega
      exact steps13 ⟨r.val,h'⟩
  let b : Fin 14 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ hi)


theorem contradiction_at (a : Atom→Bool)
    (sat : ∀ o : Origin,o.Valid 2 → CNF.Clause.eval a (o.clause 2)=true) : False := by
  have sf : ∀ i<P.inputCount,CNF.Clause.eval a (P.input i)=true := by
    intro i hi
    change i<260 at hi
    change CNF.Clause.eval a (raw i)=true
    obtain ⟨v,e⟩ := ins_all i hi
    rw [e]
    exact sat _ v
  have st : ∀ i<P.count,RupLite.checks P i=true := steps_all
  have q : 479<P.inputCount+P.count := by decide
  have final : RupLite.get P 479=[] := by decide +kernel
  have h := RupLite.all_proved (P:=P) (a:=a) sf st _ q
  rw [final,CNF.Clause.eval_nil] at h
  contradiction

#print axioms contradiction_at
end CubicAttachment.ElevenPort.Cert2
