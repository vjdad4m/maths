import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape9 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (4,2)]
def elevenFiveShapeMask9 : ℕ := 32317006063786617976165522238657656293206046019226822739721872561674375698806549122536163322631909854164862470384370545636051323118427882273176043318628341332457187711279294721015365084328109281503732444651224662508820162649957163375403832771653246464152063942196915972940940637835608400284749875355872742952215647406455258339480106434689694009808109151415429503383237626674894359163110355027899383862533759900964474213681842201330196627080512030266070274846333630771245859960584392541158610230785851026203333360632938295481343672592336341524637714568488251784492075553834732561916093587940235900928053001778146896001
private theorem elevenFiveShapeMaskOK9 : binaryLPSlots 11 elevenFiveShape9 elevenFiveShapeMask9 := by
  decide +kernel

private def elevenFiveShapeRows9 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (12, .score 2), (12, .score 3), (12, .score 4),
  (21, .score 9), (21, .score 10), (1100, .known 2047), (755, .known 2046), (755, .known 2045),
  (755, .known 2043), (755, .known 2039), (755, .known 2031)]

def elevenFiveShapeProof9 : ShapeUnsat 11 elevenFiveShape9 [] :=
  .leaf elevenFiveShapeRows9 (lpPass_from_binaryGeneric elevenFiveShape9 _
    [] elevenFiveShapeRows9 elevenFiveShapeMask9 elevenFiveShapeMaskOK9
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof9
end UnionClosedBoundary.FiniteMask
