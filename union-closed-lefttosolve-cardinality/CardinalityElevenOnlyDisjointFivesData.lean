import CardinalityOrbitSortedCheck
import CardinalityFiniteDenseProofTree
import CardinalityElevenDenseFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityElevenOnlyDisjointFivesShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]
def cardinalityElevenOnlyDisjointFivesSlots : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448280710318450446268407511633591722075539194702809692695116208601753153385228164337821560864123264960681501748541853077591091207097830333535654176465561556266554081122782598459970197254359305046603757786447094372854931633640376410719479682913048092338197396955764545455672431981566918996822004871380600306136971753943836597052321752937670246012047628951588763948334492950572887496603132752461382215527057441500512722865735561853826357969553581445296441524964460914817
theorem cardinalityElevenOnlyDisjointFivesSlots_ok : binaryLPSlots 11 cardinalityElevenOnlyDisjointFivesShape cardinalityElevenOnlyDisjointFivesSlots := by decide +kernel
def cardinalityElevenOnlyDisjointFivesFix0 : List (ℕ×Bool) := [(7,true), (25,true), (224,false), (352,false), (416,false), (448,false), (480,false), (608,false), (672,false), (704,false), (736,false), (800,false), (832,false), (864,false), (896,false), (928,false), (960,false), (1120,false), (1184,false), (1216,false), (1248,false), (1312,false), (1344,false), (1376,false), (1408,false), (1440,false), (1472,false), (1568,false), (1600,false), (1632,false), (1664,false), (1696,false), (1728,false), (1792,false), (1824,false), (1856,false), (1920,false)]
def cardinalityElevenOnlyDisjointFivesWires0_0 : List (ℕ×MaskRewire 11) := [
  (992,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1504,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1760,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1888,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1952,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6]),
  (1984,[0, 1, 2, 3, 4, 10, 6, 7, 8, 9, 5])]
def cardinalityElevenOnlyDisjointFivesWires0 : List (ℕ×MaskRewire 11) := cardinalityElevenOnlyDisjointFivesWires0_0
def cardinalityElevenOnlyDisjointFivesFix1 : List (ℕ×Bool) := (cardinalityElevenOnlyDisjointFivesWires0.map (fun p => (p.1,false))) ++ cardinalityElevenOnlyDisjointFivesFix0
def cardinalityElevenOnlyDisjointFivesFix2 : List (ℕ×Bool) := (992,true) :: cardinalityElevenOnlyDisjointFivesFix0
def cardinalityElevenOnlyDisjointFivesWires2_0 : List (ℕ×MaskRewire 11) := [
  (1504,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1760,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1888,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (1952,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10]),
  (1984,[0, 1, 2, 3, 4, 9, 6, 7, 8, 5, 10])]
def cardinalityElevenOnlyDisjointFivesWires2 : List (ℕ×MaskRewire 11) := cardinalityElevenOnlyDisjointFivesWires2_0
def cardinalityElevenOnlyDisjointFivesFix3 : List (ℕ×Bool) := (cardinalityElevenOnlyDisjointFivesWires2.map (fun p => (p.1,false))) ++ cardinalityElevenOnlyDisjointFivesFix2
def cardinalityElevenOnlyDisjointFivesFix4 : List (ℕ×Bool) := (1504,true) :: cardinalityElevenOnlyDisjointFivesFix2
def cardinalityElevenOnlyDisjointFivesWires4_0 : List (ℕ×MaskRewire 11) := [
  (1760,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1888,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (1952,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (1984,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10])]
def cardinalityElevenOnlyDisjointFivesWires4 : List (ℕ×MaskRewire 11) := cardinalityElevenOnlyDisjointFivesWires4_0
def cardinalityElevenOnlyDisjointFivesFix5 : List (ℕ×Bool) := (cardinalityElevenOnlyDisjointFivesWires4.map (fun p => (p.1,false))) ++ cardinalityElevenOnlyDisjointFivesFix4
def cardinalityElevenOnlyDisjointFivesFix6 : List (ℕ×Bool) := (1760,true) :: cardinalityElevenOnlyDisjointFivesFix4
def cardinalityElevenOnlyDisjointFivesWires6_0 : List (ℕ×MaskRewire 11) := [
  (296,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (304,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (328,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (336,[0, 1, 2, 4, 3, 7, 5, 6, 8, 10, 9]),
  (392,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (400,[0, 1, 2, 4, 3, 7, 6, 5, 8, 10, 9]),
  (552,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]
def cardinalityElevenOnlyDisjointFivesWires6_1 : List (ℕ×MaskRewire 11) := [
  (560,[0, 1, 2, 4, 3, 5, 7, 6, 10, 8, 9]),
  (584,[0, 1, 2, 3, 4, 7, 5, 6, 10, 8, 9]),
  (592,[0, 1, 2, 4, 3, 7, 5, 6, 10, 8, 9]),
  (648,[0, 1, 2, 3, 4, 7, 6, 5, 10, 8, 9]),
  (656,[0, 1, 2, 4, 3, 7, 6, 5, 10, 8, 9]),
  (1064,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1072,[0, 1, 2, 4, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenOnlyDisjointFivesWires6_2 : List (ℕ×MaskRewire 11) := [
  (1096,[0, 1, 2, 3, 4, 6, 5, 7, 10, 9, 8]),
  (1104,[0, 1, 2, 4, 3, 7, 5, 6, 10, 9, 8]),
  (1160,[0, 1, 2, 3, 4, 7, 6, 5, 10, 9, 8]),
  (1168,[0, 1, 2, 4, 3, 7, 6, 5, 10, 9, 8])]
def cardinalityElevenOnlyDisjointFivesWires6 : List (ℕ×MaskRewire 11) := cardinalityElevenOnlyDisjointFivesWires6_0 ++ cardinalityElevenOnlyDisjointFivesWires6_1 ++ cardinalityElevenOnlyDisjointFivesWires6_2
def cardinalityElevenOnlyDisjointFivesFix7 : List (ℕ×Bool) := (cardinalityElevenOnlyDisjointFivesWires6.map (fun p => (p.1,false))) ++ cardinalityElevenOnlyDisjointFivesFix6
def cardinalityElevenOnlyDisjointFivesFix8 : List (ℕ×Bool) := (296,true) :: cardinalityElevenOnlyDisjointFivesFix6

end UnionClosedBoundary.FiniteMask
