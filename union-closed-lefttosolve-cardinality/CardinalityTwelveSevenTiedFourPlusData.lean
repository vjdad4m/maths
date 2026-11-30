import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFourPlusShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (4, 1)]
def cardinalityTwelveSevenTiedFourPlusSlots : ℕ := 1044388881413152506691752710716624382576895065971976858589353558325762581703577373116209554844030401765265841639446630216302588174174106466085772566489847366392935731444515515141733047549897369750961691886403768404641172699935235700064445018838679697899897389322557664012118948805228998037412866587064699707672541797503794779210299352831402179107668002564391335920731228503205099644408991961571185224933975471533613861609638093264945900497775327340317417743633548164825378801880925670952340148042893220771510693471682301149819933184717140643095506633099538269230622596061923979474847808466814504816740839243336048153276997776918098868015678860465514417745683333721232878356347523460929977481129415084493775512471583592628803774183199557121409732306325332582617079096577735197927903553163446058437739224056037853204060207632181851873777257619750679417323454790603359484924133610832796552273928569130185801305924905735903349663648156632724840725477541823067761784337781007995883600739201561432276054405930656376327589406647953839521549399604921658365592251960393823639256014147494726143691732227846359204533911361216664184938999347754441701233576131165595945588387831066096912544509209047427148709135662697708117981133868221335884851329
def cardinalityTwelveSevenTiedFourPlusFix0 : List (ℕ×Bool) := []
def cardinalityTwelveSevenTiedFourPlusWires0_0 : List (ℕ×MaskRewire 12) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedFourPlusWires0_1 : List (ℕ×MaskRewire 12) := [
  (25,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (26,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (28,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (41,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedFourPlusWires0_2 : List (ℕ×MaskRewire 12) := [
  (42,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (44,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (49,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (50,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (52,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (56,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedFourPlusWires0_3 : List (ℕ×MaskRewire 12) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (73,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (74,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (76,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (81,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (82,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedFourPlusWires0_4 : List (ℕ×MaskRewire 12) := [
  (84,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (88,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (97,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (98,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (100,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (104,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (112,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedFourPlusWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedFourPlusWires0_0 ++ cardinalityTwelveSevenTiedFourPlusWires0_1 ++ cardinalityTwelveSevenTiedFourPlusWires0_2 ++ cardinalityTwelveSevenTiedFourPlusWires0_3 ++ cardinalityTwelveSevenTiedFourPlusWires0_4
def cardinalityTwelveSevenTiedFourPlusFix1 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedFourPlusWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedFourPlusFix0
def cardinalityTwelveSevenTiedFourPlusFix2 : List (ℕ×Bool) := (7,true) :: cardinalityTwelveSevenTiedFourPlusFix0

end UnionClosedBoundary.FiniteMask
