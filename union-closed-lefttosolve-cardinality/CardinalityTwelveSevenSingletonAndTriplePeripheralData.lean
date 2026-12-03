import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenSingletonAndTriplePeripheralShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 1), (3, 1)]
def cardinalityTwelveSevenSingletonAndTriplePeripheralSlots : ℕ := 1044388881413152506691752710716624382576895065971976858589519939073668178022855035798535998829479290069060607654445315108365642423948153870031482553871307815220280632821929156040843647403347138216286424551237394568315304552952170664553372205505751419680328123578302437094902332466530499660297424427148735019816195851985406753002345552212102264346782220021233260378533080707840536553836913518794480668944249532694011263230833354326642187443672700042254078477834055206508725751596680777409739994679467224371096719268905259472417991845031213398705957533273038586271625420654664591966528302153503315445593057579943826239385152404347778696060858987521235141058062193657379589646833990449712717058773012776264114877948997140610396425123105312331423370961771374637425390343328815003005669160019382726220743082629259988372269264085674372627552821959161052862193085153574444081439940663479203824004552811027526820341160860280084994258158922279677277902704887908409450032152041400891609098437117984813465157798635301047000465929920303592538054302575920777517804791535879162736831937851611940327686608218660477047027990410928413800327810449351473147882766272493084266891383055250740262175134129766842525931815020279514060589293881402098465695873
def cardinalityTwelveSevenSingletonAndTriplePeripheralFix0 : List (ℕ×Bool) := []
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires0_0 : List (ℕ×MaskRewire 12) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires0_1 : List (ℕ×MaskRewire 12) := [
  (25,[0, 4, 5, 2, 1, 3, 6, 7, 8, 9, 10, 11]),
  (26,[4, 0, 5, 2, 1, 3, 6, 7, 8, 9, 10, 11]),
  (28,[5, 4, 0, 2, 1, 3, 6, 7, 8, 9, 10, 11]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (41,[0, 3, 5, 1, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires0_2 : List (ℕ×MaskRewire 12) := [
  (42,[3, 1, 5, 0, 4, 2, 6, 7, 8, 9, 10, 11]),
  (44,[5, 4, 0, 2, 3, 1, 6, 7, 8, 9, 10, 11]),
  (49,[0, 4, 5, 3, 1, 2, 6, 7, 8, 9, 10, 11]),
  (50,[4, 1, 5, 3, 0, 2, 6, 7, 8, 9, 10, 11]),
  (52,[5, 4, 0, 3, 1, 2, 6, 7, 8, 9, 10, 11]),
  (56,[3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenSingletonAndTriplePeripheralWires0_0 ++ cardinalityTwelveSevenSingletonAndTriplePeripheralWires0_1 ++ cardinalityTwelveSevenSingletonAndTriplePeripheralWires0_2
def cardinalityTwelveSevenSingletonAndTriplePeripheralFix1 : List (ℕ×Bool) := (cardinalityTwelveSevenSingletonAndTriplePeripheralWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenSingletonAndTriplePeripheralFix0
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires1_0 : List (ℕ×MaskRewire 12) := [
  (131,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (133,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (134,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (137,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (138,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (140,[4, 5, 0, 1, 2, 3, 6, 7, 8, 9, 10, 11]),
  (145,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires1_1 : List (ℕ×MaskRewire 12) := [
  (146,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (148,[4, 5, 1, 3, 0, 2, 6, 7, 8, 9, 10, 11]),
  (152,[4, 5, 2, 1, 0, 3, 6, 7, 8, 9, 10, 11]),
  (161,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (162,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (164,[2, 5, 0, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (168,[3, 5, 2, 0, 4, 1, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires1_2 : List (ℕ×MaskRewire 12) := [
  (176,[4, 5, 2, 3, 0, 1, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenSingletonAndTriplePeripheralWires1_0 ++ cardinalityTwelveSevenSingletonAndTriplePeripheralWires1_1 ++ cardinalityTwelveSevenSingletonAndTriplePeripheralWires1_2
def cardinalityTwelveSevenSingletonAndTriplePeripheralFix2 : List (ℕ×Bool) := (cardinalityTwelveSevenSingletonAndTriplePeripheralWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenSingletonAndTriplePeripheralFix1
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires2_0 : List (ℕ×MaskRewire 12) := [
  (2051,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2053,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2054,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2057,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2058,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2060,[4, 5, 0, 1, 2, 3, 6, 7, 8, 9, 10, 11]),
  (2065,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires2_1 : List (ℕ×MaskRewire 12) := [
  (2066,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (2068,[4, 5, 1, 3, 0, 2, 6, 7, 8, 9, 10, 11]),
  (2072,[4, 5, 2, 1, 0, 3, 6, 7, 8, 9, 10, 11]),
  (2081,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (2082,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (2084,[2, 5, 0, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (2088,[3, 5, 2, 0, 4, 1, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires2_2 : List (ℕ×MaskRewire 12) := [
  (2096,[4, 5, 2, 3, 0, 1, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenSingletonAndTriplePeripheralWires2 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenSingletonAndTriplePeripheralWires2_0 ++ cardinalityTwelveSevenSingletonAndTriplePeripheralWires2_1 ++ cardinalityTwelveSevenSingletonAndTriplePeripheralWires2_2
def cardinalityTwelveSevenSingletonAndTriplePeripheralFix3 : List (ℕ×Bool) := (cardinalityTwelveSevenSingletonAndTriplePeripheralWires2.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenSingletonAndTriplePeripheralFix2
def cardinalityTwelveSevenSingletonAndTriplePeripheralFix4 : List (ℕ×Bool) := (2051,true) :: cardinalityTwelveSevenSingletonAndTriplePeripheralFix2
def cardinalityTwelveSevenSingletonAndTriplePeripheralFix5 : List (ℕ×Bool) := (131,true) :: cardinalityTwelveSevenSingletonAndTriplePeripheralFix1
def cardinalityTwelveSevenSingletonAndTriplePeripheralFix6 : List (ℕ×Bool) := (7,true) :: cardinalityTwelveSevenSingletonAndTriplePeripheralFix0

end UnionClosedBoundary.FiniteMask
