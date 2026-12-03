import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveNinePairPeripheralTwoTripleBranchShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (2, 1)]
def cardinalityTwelveNinePairPeripheralTwoTripleBranchSlots : ℕ := 1044388881413152506691752710716624382579964249047383780384233483283953907971557456848826811934997558340890106714439262837987573438185793607263236087851365200051875641980331233831654138225785083950552277465749725235095346794307599601916087333516532942974033504539897429691338256245201060803893914535756384924757041798244241656545641414576100988009517891277903053850630109607319540033880632242425456060133987088207847373509950857727512811482781670828018113209720114284072997393858163499270978309699957424710578987073444572763318159833574532646489798945574958473004210188066328895847831247204678440743320387998150138858337668362161591955643880615274713955916009168703705513380347854170759664756972360814185482504476372647725662510341492850138072025376220195482970480907902009611104045531736248162006196215742812380433272012634096866104103700347332559843524179154734624559626719470027598195868240893387431318459967052619601103220461625725060271813547134928096464814871798091379435037929690372978283952154032308380471418378173326768984138097065662559738148338973790452415526854909357491090323386255961375108782570939958225297096155258038527609985843035953771099418294401753662733936739514461163328973118028379711758011590859131812303136897
def cardinalityTwelveNinePairPeripheralTwoTripleBranchFix0 : List (ℕ×Bool) := [(7,true), (25,true)]
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires0_0 : List (ℕ×MaskRewire 12) := [
  (42,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (44,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (50,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (52,[0, 2, 1, 4, 3, 5, 6, 8, 7, 9, 10, 11]),
  (74,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (76,[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10, 11]),
  (82,[0, 1, 2, 4, 3, 8, 5, 7, 6, 9, 10, 11])]
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires0_1 : List (ℕ×MaskRewire 12) := [
  (84,[0, 2, 1, 4, 3, 8, 5, 6, 7, 9, 10, 11]),
  (138,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (140,[0, 2, 1, 3, 4, 8, 6, 5, 7, 9, 10, 11]),
  (146,[0, 1, 2, 4, 3, 8, 6, 5, 7, 9, 10, 11]),
  (148,[0, 2, 1, 4, 3, 8, 6, 5, 7, 9, 10, 11]),
  (266,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (268,[0, 2, 1, 3, 4, 8, 6, 7, 5, 9, 10, 11])]
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires0_2 : List (ℕ×MaskRewire 12) := [
  (274,[0, 1, 2, 4, 3, 8, 6, 7, 5, 9, 10, 11]),
  (276,[0, 2, 1, 4, 3, 8, 6, 7, 5, 9, 10, 11])]
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveNinePairPeripheralTwoTripleBranchWires0_0 ++ cardinalityTwelveNinePairPeripheralTwoTripleBranchWires0_1 ++ cardinalityTwelveNinePairPeripheralTwoTripleBranchWires0_2
def cardinalityTwelveNinePairPeripheralTwoTripleBranchFix1 : List (ℕ×Bool) := (cardinalityTwelveNinePairPeripheralTwoTripleBranchWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveNinePairPeripheralTwoTripleBranchFix0
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires1_0 : List (ℕ×MaskRewire 12) := [
  (98,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (100,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (162,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (164,[0, 2, 1, 3, 4, 6, 8, 5, 7, 9, 10, 11]),
  (194,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (196,[0, 2, 1, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (290,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires1_1 : List (ℕ×MaskRewire 12) := [
  (292,[0, 2, 1, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (322,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (324,[0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10, 11]),
  (386,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (388,[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11])]
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveNinePairPeripheralTwoTripleBranchWires1_0 ++ cardinalityTwelveNinePairPeripheralTwoTripleBranchWires1_1
def cardinalityTwelveNinePairPeripheralTwoTripleBranchFix2 : List (ℕ×Bool) := (cardinalityTwelveNinePairPeripheralTwoTripleBranchWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveNinePairPeripheralTwoTripleBranchFix1
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires2_0 : List (ℕ×MaskRewire 12) := [
  (104,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (112,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (168,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (176,[0, 1, 2, 4, 3, 6, 8, 5, 7, 9, 10, 11]),
  (200,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (208,[0, 1, 2, 4, 3, 7, 6, 5, 8, 9, 10, 11]),
  (296,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires2_1 : List (ℕ×MaskRewire 12) := [
  (304,[0, 1, 2, 4, 3, 5, 8, 7, 6, 9, 10, 11]),
  (328,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (336,[0, 1, 2, 4, 3, 7, 5, 8, 6, 9, 10, 11]),
  (392,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (400,[0, 1, 2, 4, 3, 7, 8, 5, 6, 9, 10, 11])]
def cardinalityTwelveNinePairPeripheralTwoTripleBranchWires2 : List (ℕ×MaskRewire 12) := cardinalityTwelveNinePairPeripheralTwoTripleBranchWires2_0 ++ cardinalityTwelveNinePairPeripheralTwoTripleBranchWires2_1
def cardinalityTwelveNinePairPeripheralTwoTripleBranchFix3 : List (ℕ×Bool) := (cardinalityTwelveNinePairPeripheralTwoTripleBranchWires2.map (fun p => (p.1,false))) ++ cardinalityTwelveNinePairPeripheralTwoTripleBranchFix2
def cardinalityTwelveNinePairPeripheralTwoTripleBranchFix4 : List (ℕ×Bool) := (104,true) :: cardinalityTwelveNinePairPeripheralTwoTripleBranchFix2
def cardinalityTwelveNinePairPeripheralTwoTripleBranchFix5 : List (ℕ×Bool) := (98,true) :: cardinalityTwelveNinePairPeripheralTwoTripleBranchFix1
def cardinalityTwelveNinePairPeripheralTwoTripleBranchFix6 : List (ℕ×Bool) := (42,true) :: cardinalityTwelveNinePairPeripheralTwoTripleBranchFix0

end UnionClosedBoundary.FiniteMask
