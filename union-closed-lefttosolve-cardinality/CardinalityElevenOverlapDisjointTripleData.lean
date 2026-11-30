import CardinalityOrbitSortedCheck
import CardinalityFiniteDenseProofTree
import CardinalityElevenDenseFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityElevenOverlapDisjointTripleShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]
def cardinalityElevenOverlapDisjointTripleSlots : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448280710318450446268407511633591722075539194702809692695116208601753153385228164337821560864123264960681501748541853077591091207097830333535654176465561556266554081122782598459970197254359305046603757786447094372854931633640376410719479682913048092338197396955764545455672431981566918996822004871380600306136971753943836597052321752937670246012047628951588763948334492950572887496603132752461382215527057441500512722865735561853826357969553581445296441524964460914817
theorem cardinalityElevenOverlapDisjointTripleSlots_ok : binaryLPSlots 11 cardinalityElevenOverlapDisjointTripleShape cardinalityElevenOverlapDisjointTripleSlots := by decide +kernel
def cardinalityElevenOverlapDisjointTripleFix0 : List (ℕ×Bool) := [(7,true), (25,true), (224,true)]
def cardinalityElevenOverlapDisjointTripleWires0_0 : List (ℕ×MaskRewire 11) := [
  (290,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (292,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (324,[0, 2, 1, 3, 4, 7, 5, 6, 8, 10, 9]),
  (386,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (388,[0, 2, 1, 3, 4, 7, 6, 5, 8, 10, 9]),
  (546,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]
def cardinalityElevenOverlapDisjointTripleWires0_1 : List (ℕ×MaskRewire 11) := [
  (548,[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9]),
  (578,[0, 1, 2, 3, 4, 7, 5, 6, 10, 8, 9]),
  (580,[0, 2, 1, 3, 4, 7, 5, 6, 10, 8, 9]),
  (642,[0, 1, 2, 3, 4, 7, 6, 5, 10, 8, 9]),
  (644,[0, 2, 1, 3, 4, 7, 6, 5, 10, 8, 9]),
  (1058,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1060,[0, 2, 1, 3, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenOverlapDisjointTripleWires0_2 : List (ℕ×MaskRewire 11) := [
  (1090,[0, 1, 2, 3, 4, 6, 5, 7, 10, 9, 8]),
  (1092,[0, 2, 1, 3, 4, 7, 5, 6, 10, 9, 8]),
  (1154,[0, 1, 2, 3, 4, 7, 6, 5, 10, 9, 8]),
  (1156,[0, 2, 1, 3, 4, 7, 6, 5, 10, 9, 8])]
def cardinalityElevenOverlapDisjointTripleWires0 : List (ℕ×MaskRewire 11) := cardinalityElevenOverlapDisjointTripleWires0_0 ++ cardinalityElevenOverlapDisjointTripleWires0_1 ++ cardinalityElevenOverlapDisjointTripleWires0_2
def cardinalityElevenOverlapDisjointTripleFix1 : List (ℕ×Bool) := (cardinalityElevenOverlapDisjointTripleWires0.map (fun p => (p.1,false))) ++ cardinalityElevenOverlapDisjointTripleFix0
def cardinalityElevenOverlapDisjointTripleWires1_0 : List (ℕ×MaskRewire 11) := [
  (296,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (304,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (328,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (336,[0, 1, 2, 4, 3, 7, 5, 6, 8, 10, 9]),
  (392,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (400,[0, 1, 2, 4, 3, 7, 6, 5, 8, 10, 9]),
  (552,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]
def cardinalityElevenOverlapDisjointTripleWires1_1 : List (ℕ×MaskRewire 11) := [
  (560,[0, 1, 2, 4, 3, 5, 7, 6, 10, 8, 9]),
  (584,[0, 1, 2, 3, 4, 7, 5, 6, 10, 8, 9]),
  (592,[0, 1, 2, 4, 3, 7, 5, 6, 10, 8, 9]),
  (648,[0, 1, 2, 3, 4, 7, 6, 5, 10, 8, 9]),
  (656,[0, 1, 2, 4, 3, 7, 6, 5, 10, 8, 9]),
  (1064,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1072,[0, 1, 2, 4, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenOverlapDisjointTripleWires1_2 : List (ℕ×MaskRewire 11) := [
  (1096,[0, 1, 2, 3, 4, 6, 5, 7, 10, 9, 8]),
  (1104,[0, 1, 2, 4, 3, 7, 5, 6, 10, 9, 8]),
  (1160,[0, 1, 2, 3, 4, 7, 6, 5, 10, 9, 8]),
  (1168,[0, 1, 2, 4, 3, 7, 6, 5, 10, 9, 8])]
def cardinalityElevenOverlapDisjointTripleWires1 : List (ℕ×MaskRewire 11) := cardinalityElevenOverlapDisjointTripleWires1_0 ++ cardinalityElevenOverlapDisjointTripleWires1_1 ++ cardinalityElevenOverlapDisjointTripleWires1_2
def cardinalityElevenOverlapDisjointTripleFix2 : List (ℕ×Bool) := (cardinalityElevenOverlapDisjointTripleWires1.map (fun p => (p.1,false))) ++ cardinalityElevenOverlapDisjointTripleFix1
def cardinalityElevenOverlapDisjointTripleWires2_0 : List (ℕ×MaskRewire 11) := [
  (800,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (1312,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344,[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408,[0, 1, 2, 3, 4, 7, 6, 5, 8, 10, 9]),
  (1568,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenOverlapDisjointTripleWires2_1 : List (ℕ×MaskRewire 11) := [
  (1600,[0, 1, 2, 3, 4, 7, 5, 6, 10, 8, 9]),
  (1664,[0, 1, 2, 3, 4, 7, 6, 5, 10, 8, 9])]
def cardinalityElevenOverlapDisjointTripleWires2 : List (ℕ×MaskRewire 11) := cardinalityElevenOverlapDisjointTripleWires2_0 ++ cardinalityElevenOverlapDisjointTripleWires2_1
def cardinalityElevenOverlapDisjointTripleFix3 : List (ℕ×Bool) := (cardinalityElevenOverlapDisjointTripleWires2.map (fun p => (p.1,false))) ++ cardinalityElevenOverlapDisjointTripleFix2
def cardinalityElevenOverlapDisjointTripleFix4 : List (ℕ×Bool) := (800,true) :: cardinalityElevenOverlapDisjointTripleFix2
def cardinalityElevenOverlapDisjointTripleFix5 : List (ℕ×Bool) := (296,true) :: cardinalityElevenOverlapDisjointTripleFix1
def cardinalityElevenOverlapDisjointTripleFix6 : List (ℕ×Bool) := (290,true) :: cardinalityElevenOverlapDisjointTripleFix0

end UnionClosedBoundary.FiniteMask
