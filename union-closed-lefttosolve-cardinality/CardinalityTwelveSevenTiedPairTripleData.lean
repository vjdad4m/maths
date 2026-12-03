import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedPairTripleShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (3, 0)]
def cardinalityTwelveSevenTiedPairTripleSlots : ℕ := 1044388881413152506691752710716624382576895065971976858589353558325762581703577373116209554844030401765265841639446656722284953831493786551191747038796329640550124263895999995195306242893306691360165672640362320721651682498218912705115253937752810016335848159227733551872076488706189010357492344792923491130137463242696808475563881157113645961891576127938003246670450089515590863738827070854917463493447100592727175997370232207151763974798135296904729589060674636093796021909900246807583388455564416653465779863919098183989598387485940099186633366791055807840764187811730293452130493410980128860529020812521151196098438362662118439501913959534054770436019718459333175519329378161883800040390789679679501158893881694677732927884932153849213006364026966888138117507841233500824648134509694845369935923880190105435770094082196160456868014138363056174187457808343774294939182615802016441787905550542049512035511427297697402636954993840491070878276300468856063614408898200762978976394532361050445122177768609949680616668070712505734078726870429535821867685801362276336854732661521739894306751899484734212409620541595170450688249937240761078438048808798870899927755082484322249192240327260956159155085254478984551017880897443442854195685505
def cardinalityTwelveSevenTiedPairTripleFix0 : List (ℕ×Bool) := []
def cardinalityTwelveSevenTiedPairTripleWires0_0 : List (ℕ×MaskRewire 12) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires0_1 : List (ℕ×MaskRewire 12) := [
  (25,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (26,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (28,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (41,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires0_2 : List (ℕ×MaskRewire 12) := [
  (42,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (44,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (49,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (50,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (52,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (56,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires0_3 : List (ℕ×MaskRewire 12) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (73,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (74,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (76,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (81,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (82,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires0_4 : List (ℕ×MaskRewire 12) := [
  (84,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (88,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (97,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (98,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (100,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (104,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (112,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires0_0 ++ cardinalityTwelveSevenTiedPairTripleWires0_1 ++ cardinalityTwelveSevenTiedPairTripleWires0_2 ++ cardinalityTwelveSevenTiedPairTripleWires0_3 ++ cardinalityTwelveSevenTiedPairTripleWires0_4
def cardinalityTwelveSevenTiedPairTripleFix1 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix0
def cardinalityTwelveSevenTiedPairTripleWires1_0 : List (ℕ×MaskRewire 12) := [
  (385,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (386,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (388,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (392,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (400,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (416,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (448,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires1_0
def cardinalityTwelveSevenTiedPairTripleFix2 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix1
def cardinalityTwelveSevenTiedPairTripleWires2_0 : List (ℕ×MaskRewire 12) := [
  (3584,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires2 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires2_0
def cardinalityTwelveSevenTiedPairTripleFix3 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires2.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix2
def cardinalityTwelveSevenTiedPairTripleWires3_0 : List (ℕ×MaskRewire 12) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (27,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (29,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (30,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (39,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (43,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires3_1 : List (ℕ×MaskRewire 12) := [
  (45,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (46,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (51,[0, 1, 5, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (53,[0, 5, 1, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (54,[5, 1, 0, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (57,[0, 6, 5, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (58,[6, 1, 5, 0, 3, 2, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires3_2 : List (ℕ×MaskRewire 12) := [
  (60,[5, 6, 0, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (71,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (75,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (77,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (78,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (83,[0, 1, 4, 6, 2, 5, 3, 7, 8, 9, 10, 11]),
  (85,[0, 4, 2, 6, 1, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires3_3 : List (ℕ×MaskRewire 12) := [
  (86,[4, 1, 2, 6, 0, 5, 3, 7, 8, 9, 10, 11]),
  (89,[0, 6, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (90,[6, 0, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (92,[5, 6, 0, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (99,[0, 1, 5, 6, 4, 2, 3, 7, 8, 9, 10, 11]),
  (101,[0, 5, 2, 6, 4, 1, 3, 7, 8, 9, 10, 11]),
  (102,[5, 1, 2, 6, 4, 0, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires3_4 : List (ℕ×MaskRewire 12) := [
  (105,[0, 6, 5, 1, 4, 2, 3, 7, 8, 9, 10, 11]),
  (106,[6, 1, 5, 0, 4, 2, 3, 7, 8, 9, 10, 11]),
  (108,[5, 6, 0, 1, 4, 3, 2, 7, 8, 9, 10, 11]),
  (113,[0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11]),
  (114,[4, 1, 5, 6, 0, 2, 3, 7, 8, 9, 10, 11]),
  (116,[5, 6, 0, 4, 3, 1, 2, 7, 8, 9, 10, 11]),
  (120,[4, 6, 5, 1, 3, 2, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires3 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires3_0 ++ cardinalityTwelveSevenTiedPairTripleWires3_1 ++ cardinalityTwelveSevenTiedPairTripleWires3_2 ++ cardinalityTwelveSevenTiedPairTripleWires3_3 ++ cardinalityTwelveSevenTiedPairTripleWires3_4
def cardinalityTwelveSevenTiedPairTripleFix4 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires3.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix3
def cardinalityTwelveSevenTiedPairTripleWires4_0 : List (ℕ×MaskRewire 12) := [
  (391,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (395,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (397,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (398,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (403,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (405,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (406,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires4_1 : List (ℕ×MaskRewire 12) := [
  (409,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (410,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (412,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (419,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (421,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (422,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (425,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires4_2 : List (ℕ×MaskRewire 12) := [
  (426,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (428,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (433,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (434,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (436,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (440,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (451,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires4_3 : List (ℕ×MaskRewire 12) := [
  (453,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (454,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (457,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (458,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (460,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (465,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (466,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires4_4 : List (ℕ×MaskRewire 12) := [
  (468,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (472,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (481,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (482,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (484,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (488,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (496,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires4 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires4_0 ++ cardinalityTwelveSevenTiedPairTripleWires4_1 ++ cardinalityTwelveSevenTiedPairTripleWires4_2 ++ cardinalityTwelveSevenTiedPairTripleWires4_3 ++ cardinalityTwelveSevenTiedPairTripleWires4_4
def cardinalityTwelveSevenTiedPairTripleFix5 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires4.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix4
def cardinalityTwelveSevenTiedPairTripleWires5_0 : List (ℕ×MaskRewire 12) := [
  (399,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (407,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (411,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (413,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (414,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (423,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (427,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires5_1 : List (ℕ×MaskRewire 12) := [
  (429,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (430,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (435,[0, 1, 5, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (437,[0, 5, 1, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (438,[5, 1, 0, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (441,[0, 6, 5, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (442,[6, 1, 5, 0, 3, 2, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires5_2 : List (ℕ×MaskRewire 12) := [
  (444,[5, 6, 0, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (455,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (459,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (461,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (462,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (467,[0, 1, 4, 6, 2, 5, 3, 7, 8, 9, 10, 11]),
  (469,[0, 4, 2, 6, 1, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires5_3 : List (ℕ×MaskRewire 12) := [
  (470,[4, 1, 2, 6, 0, 5, 3, 7, 8, 9, 10, 11]),
  (473,[0, 6, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (474,[6, 0, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (476,[5, 6, 0, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (483,[0, 1, 5, 6, 4, 2, 3, 7, 8, 9, 10, 11]),
  (485,[0, 5, 2, 6, 4, 1, 3, 7, 8, 9, 10, 11]),
  (486,[5, 1, 2, 6, 4, 0, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires5_4 : List (ℕ×MaskRewire 12) := [
  (489,[0, 6, 5, 1, 4, 2, 3, 7, 8, 9, 10, 11]),
  (490,[6, 1, 5, 0, 4, 2, 3, 7, 8, 9, 10, 11]),
  (492,[5, 6, 0, 1, 4, 3, 2, 7, 8, 9, 10, 11]),
  (497,[0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11]),
  (498,[4, 1, 5, 6, 0, 2, 3, 7, 8, 9, 10, 11]),
  (500,[5, 6, 0, 4, 3, 1, 2, 7, 8, 9, 10, 11]),
  (504,[4, 6, 5, 1, 3, 2, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires5 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires5_0 ++ cardinalityTwelveSevenTiedPairTripleWires5_1 ++ cardinalityTwelveSevenTiedPairTripleWires5_2 ++ cardinalityTwelveSevenTiedPairTripleWires5_3 ++ cardinalityTwelveSevenTiedPairTripleWires5_4
def cardinalityTwelveSevenTiedPairTripleFix6 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires5.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix5
def cardinalityTwelveSevenTiedPairTripleFix7 : List (ℕ×Bool) := (399,true) :: cardinalityTwelveSevenTiedPairTripleFix5
def cardinalityTwelveSevenTiedPairTripleFix8 : List (ℕ×Bool) := (391,true) :: cardinalityTwelveSevenTiedPairTripleFix4
def cardinalityTwelveSevenTiedPairTripleFix9 : List (ℕ×Bool) := (15,true) :: cardinalityTwelveSevenTiedPairTripleFix3
def cardinalityTwelveSevenTiedPairTripleWires9_0 : List (ℕ×MaskRewire 12) := [
  (51,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (53,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (54,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (57,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (58,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (60,[2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11]),
  (83,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires9_1 : List (ℕ×MaskRewire 12) := [
  (85,[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (86,[2, 1, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (89,[0, 3, 2, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (90,[3, 1, 2, 0, 4, 6, 5, 7, 8, 9, 10, 11]),
  (92,[2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (99,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (101,[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires9_2 : List (ℕ×MaskRewire 12) := [
  (102,[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (105,[0, 3, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (106,[3, 0, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (108,[2, 3, 0, 1, 6, 4, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires9 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires9_0 ++ cardinalityTwelveSevenTiedPairTripleWires9_1 ++ cardinalityTwelveSevenTiedPairTripleWires9_2
def cardinalityTwelveSevenTiedPairTripleFix10 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires9.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix9
def cardinalityTwelveSevenTiedPairTripleWires10_0 : List (ℕ×MaskRewire 12) := [
  (403,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (405,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (406,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (409,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (410,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (412,[2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (419,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires10_1 : List (ℕ×MaskRewire 12) := [
  (421,[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (422,[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (425,[0, 3, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (426,[3, 0, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (428,[2, 3, 0, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (451,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (453,[0, 2, 1, 3, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires10_2 : List (ℕ×MaskRewire 12) := [
  (454,[2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (457,[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]),
  (458,[3, 1, 2, 0, 6, 5, 4, 7, 8, 9, 10, 11]),
  (460,[2, 3, 0, 1, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires10 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires10_0 ++ cardinalityTwelveSevenTiedPairTripleWires10_1 ++ cardinalityTwelveSevenTiedPairTripleWires10_2
def cardinalityTwelveSevenTiedPairTripleFix11 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires10.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix10
def cardinalityTwelveSevenTiedPairTripleFix12 : List (ℕ×Bool) := (403,true) :: cardinalityTwelveSevenTiedPairTripleFix10
def cardinalityTwelveSevenTiedPairTripleFix13 : List (ℕ×Bool) := (51,true) :: cardinalityTwelveSevenTiedPairTripleFix9
def cardinalityTwelveSevenTiedPairTripleFix14 : List (ℕ×Bool) := (3584,true) :: cardinalityTwelveSevenTiedPairTripleFix2
def cardinalityTwelveSevenTiedPairTripleFix15 : List (ℕ×Bool) := (385,true) :: cardinalityTwelveSevenTiedPairTripleFix1
def cardinalityTwelveSevenTiedPairTripleFix16 : List (ℕ×Bool) := (7,true) :: cardinalityTwelveSevenTiedPairTripleFix0
def cardinalityTwelveSevenTiedPairTripleWires16_0 : List (ℕ×MaskRewire 12) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (42,[2, 0, 1, 4, 5, 3, 6, 7, 8, 9, 10, 11]),
  (44,[2, 1, 0, 4, 6, 3, 5, 7, 8, 9, 10, 11]),
  (49,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires16_1 : List (ℕ×MaskRewire 12) := [
  (50,[2, 0, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (52,[2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (73,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (74,[1, 0, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (76,[2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (81,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (82,[2, 0, 1, 5, 4, 6, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires16_2 : List (ℕ×MaskRewire 12) := [
  (84,[2, 1, 0, 5, 3, 6, 4, 7, 8, 9, 10, 11]),
  (97,[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (98,[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (100,[2, 1, 0, 5, 6, 3, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires16 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires16_0 ++ cardinalityTwelveSevenTiedPairTripleWires16_1 ++ cardinalityTwelveSevenTiedPairTripleWires16_2
def cardinalityTwelveSevenTiedPairTripleFix17 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires16.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix16
def cardinalityTwelveSevenTiedPairTripleWires17_0 : List (ℕ×MaskRewire 12) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 2, 1, 6, 3, 5, 4, 7, 8, 9, 10, 11]),
  (22,[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 10, 11]),
  (35,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires17_1 : List (ℕ×MaskRewire 12) := [
  (37,[0, 2, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (38,[2, 0, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (67,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (69,[0, 2, 1, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (70,[2, 1, 0, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires17 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires17_0 ++ cardinalityTwelveSevenTiedPairTripleWires17_1
def cardinalityTwelveSevenTiedPairTripleFix18 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires17.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix17
def cardinalityTwelveSevenTiedPairTripleWires18_0 : List (ℕ×MaskRewire 12) := [
  (56,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (88,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (104,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (112,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires18 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires18_0
def cardinalityTwelveSevenTiedPairTripleFix19 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires18.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix18
def cardinalityTwelveSevenTiedPairTripleWires19_0 : List (ℕ×MaskRewire 12) := [
  (392,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (400,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (416,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (448,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires19 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires19_0
def cardinalityTwelveSevenTiedPairTripleFix20 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires19.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix19
def cardinalityTwelveSevenTiedPairTripleWires20_0 : List (ℕ×MaskRewire 12) := [
  (385,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (386,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (388,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires20 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires20_0
def cardinalityTwelveSevenTiedPairTripleFix21 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires20.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix20
def cardinalityTwelveSevenTiedPairTripleWires21_0 : List (ℕ×MaskRewire 12) := [
  (3584,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires21 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires21_0
def cardinalityTwelveSevenTiedPairTripleFix22 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires21.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix21
def cardinalityTwelveSevenTiedPairTripleWires22_0 : List (ℕ×MaskRewire 12) := [
  (27,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (29,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (30,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (43,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (45,[0, 2, 1, 4, 6, 3, 5, 7, 8, 9, 10, 11]),
  (46,[2, 0, 1, 4, 5, 3, 6, 7, 8, 9, 10, 11]),
  (51,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires22_1 : List (ℕ×MaskRewire 12) := [
  (53,[0, 2, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (54,[2, 0, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (75,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (77,[0, 2, 1, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (78,[2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (83,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (85,[0, 2, 1, 5, 3, 6, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires22_2 : List (ℕ×MaskRewire 12) := [
  (86,[2, 0, 1, 5, 4, 6, 3, 7, 8, 9, 10, 11]),
  (99,[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (101,[0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (102,[2, 1, 0, 5, 6, 3, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedPairTripleWires22 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedPairTripleWires22_0 ++ cardinalityTwelveSevenTiedPairTripleWires22_1 ++ cardinalityTwelveSevenTiedPairTripleWires22_2
def cardinalityTwelveSevenTiedPairTripleFix23 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedPairTripleWires22.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedPairTripleFix22
def cardinalityTwelveSevenTiedPairTripleFix24 : List (ℕ×Bool) := (27,true) :: cardinalityTwelveSevenTiedPairTripleFix22
def cardinalityTwelveSevenTiedPairTripleFix25 : List (ℕ×Bool) := (3584,true) :: cardinalityTwelveSevenTiedPairTripleFix21
def cardinalityTwelveSevenTiedPairTripleFix26 : List (ℕ×Bool) := (385,true) :: cardinalityTwelveSevenTiedPairTripleFix20
def cardinalityTwelveSevenTiedPairTripleFix27 : List (ℕ×Bool) := (392,true) :: cardinalityTwelveSevenTiedPairTripleFix19
def cardinalityTwelveSevenTiedPairTripleFix28 : List (ℕ×Bool) := (56,true) :: cardinalityTwelveSevenTiedPairTripleFix18
def cardinalityTwelveSevenTiedPairTripleFix29 : List (ℕ×Bool) := (11,true) :: cardinalityTwelveSevenTiedPairTripleFix17
def cardinalityTwelveSevenTiedPairTripleFix30 : List (ℕ×Bool) := (25,true) :: cardinalityTwelveSevenTiedPairTripleFix16

end UnionClosedBoundary.FiniteMask
