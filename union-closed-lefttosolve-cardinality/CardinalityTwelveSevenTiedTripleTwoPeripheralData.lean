import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedTripleTwoPeripheralShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (3, 2)]
def cardinalityTwelveSevenTiedTripleTwoPeripheralSlots : ℕ := 1044388881413152506691752710716624382576895065971976858589353558325762581703577373116209554844030401765265841639446630216302588174174106466085772566489847366392935731444515515141733047549897369750961691886403768404641172699935235700064445018838679697899897389322557664014095855284211562031067093026902663047976313268138828692002846057923133631460245178967961394422021319297924936885579399939064481193414789265935820780699836072606293943503796807178048708061207590247561476652286738587873085727726252300185347706247339840369728174652772813711330169481731448147691342773629691213625755474281494864379572110702977740048452881165198913336718925834568718679335586658201150882979532867305608660359654403810995433709409391410290611038374863715212216540147394223891798450295476327602869796692952295880625023414802008778377227316300486347785045211322896124833553598578580339951545215670113073747372829659163578024691101253152733301674577828087144775278089755017571752169067283044085651919798197981019800953131852949227833200835678526134536230376475629558735031760006606587421848409129446804906278684763060874403940159872742762753187187033210776327949534038000169871556788116927579539150264090085777034738191620843552270158253626185892340754561
def cardinalityTwelveSevenTiedTripleTwoPeripheralFix0 : List (ℕ×Bool) := []
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_0 : List (ℕ×MaskRewire 12) := [
  (1027,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (1029,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (1030,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (1033,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (1034,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (1036,[5, 6, 1, 0, 2, 3, 4, 7, 8, 9, 10, 11]),
  (1041,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_1 : List (ℕ×MaskRewire 12) := [
  (1042,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (1044,[5, 6, 0, 3, 1, 2, 4, 7, 8, 9, 10, 11]),
  (1048,[5, 6, 2, 0, 1, 3, 4, 7, 8, 9, 10, 11]),
  (1057,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (1058,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (1060,[5, 6, 1, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (1064,[5, 6, 2, 1, 4, 0, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_2 : List (ℕ×MaskRewire 12) := [
  (1072,[5, 6, 2, 3, 1, 0, 4, 7, 8, 9, 10, 11]),
  (1089,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (1090,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (1092,[2, 6, 0, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (1096,[3, 6, 2, 0, 4, 5, 1, 7, 8, 9, 10, 11]),
  (1104,[4, 6, 2, 3, 0, 5, 1, 7, 8, 9, 10, 11]),
  (1120,[5, 6, 2, 3, 4, 0, 1, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_3 : List (ℕ×MaskRewire 12) := [
  (2051,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]),
  (2053,[0, 6, 1, 5, 2, 3, 4, 7, 8, 9, 11, 10]),
  (2054,[5, 0, 1, 6, 2, 3, 4, 7, 8, 9, 11, 10]),
  (2057,[1, 6, 5, 0, 2, 3, 4, 7, 8, 9, 11, 10]),
  (2058,[5, 1, 6, 0, 2, 3, 4, 7, 8, 9, 11, 10]),
  (2060,[5, 6, 1, 0, 2, 3, 4, 7, 8, 9, 11, 10]),
  (2065,[0, 6, 2, 4, 1, 3, 5, 7, 8, 9, 11, 10])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_4 : List (ℕ×MaskRewire 12) := [
  (2066,[5, 0, 2, 4, 1, 3, 6, 7, 8, 9, 11, 10]),
  (2068,[5, 6, 1, 2, 0, 3, 4, 7, 8, 9, 11, 10]),
  (2072,[5, 6, 2, 0, 1, 3, 4, 7, 8, 9, 11, 10]),
  (2081,[0, 5, 2, 4, 3, 1, 6, 7, 8, 9, 11, 10]),
  (2082,[5, 0, 2, 4, 3, 1, 6, 7, 8, 9, 11, 10]),
  (2084,[5, 6, 1, 3, 2, 0, 4, 7, 8, 9, 11, 10]),
  (2088,[5, 6, 3, 0, 2, 1, 4, 7, 8, 9, 11, 10])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_5 : List (ℕ×MaskRewire 12) := [
  (2096,[5, 6, 2, 3, 1, 0, 4, 7, 8, 9, 11, 10]),
  (2113,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 11, 10]),
  (2114,[5, 1, 6, 4, 2, 3, 0, 7, 8, 9, 11, 10]),
  (2116,[5, 6, 1, 4, 2, 3, 0, 7, 8, 9, 11, 10]),
  (2120,[5, 6, 4, 0, 2, 3, 1, 7, 8, 9, 11, 10]),
  (2128,[5, 6, 2, 4, 1, 3, 0, 7, 8, 9, 11, 10]),
  (2144,[5, 6, 2, 3, 4, 0, 1, 7, 8, 9, 11, 10])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_0 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_1 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_2 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_3 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_4 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires0_5
def cardinalityTwelveSevenTiedTripleTwoPeripheralFix1 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedTripleTwoPeripheralWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedTripleTwoPeripheralFix0
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_0 : List (ℕ×MaskRewire 12) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_1 : List (ℕ×MaskRewire 12) := [
  (25,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (26,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (28,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (41,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_2 : List (ℕ×MaskRewire 12) := [
  (42,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (44,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (49,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (50,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (52,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (56,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_3 : List (ℕ×MaskRewire 12) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (73,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (74,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (76,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (81,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (82,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_4 : List (ℕ×MaskRewire 12) := [
  (84,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (88,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (97,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (98,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (100,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (104,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (112,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_0 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_1 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_2 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_3 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires1_4
def cardinalityTwelveSevenTiedTripleTwoPeripheralFix2 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedTripleTwoPeripheralWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedTripleTwoPeripheralFix1
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires2_0 : List (ℕ×MaskRewire 12) := [
  (3073,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (3074,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (3076,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (3080,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (3088,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (3104,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (3136,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires2 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedTripleTwoPeripheralWires2_0
def cardinalityTwelveSevenTiedTripleTwoPeripheralFix3 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedTripleTwoPeripheralWires2.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedTripleTwoPeripheralFix2
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_0 : List (ℕ×MaskRewire 12) := [
  (1031,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (1035,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (1037,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (1038,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (1043,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (1045,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (1046,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_1 : List (ℕ×MaskRewire 12) := [
  (1049,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (1050,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (1052,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (1059,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (1061,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (1062,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (1065,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_2 : List (ℕ×MaskRewire 12) := [
  (1066,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (1068,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (1073,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (1074,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (1076,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (1080,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (1091,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_3 : List (ℕ×MaskRewire 12) := [
  (1093,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (1094,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (1097,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (1098,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (1100,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (1105,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (1106,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_4 : List (ℕ×MaskRewire 12) := [
  (1108,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (1112,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (1121,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (1122,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (1124,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (1128,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (1136,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_5 : List (ℕ×MaskRewire 12) := [
  (2055,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]),
  (2059,[0, 2, 5, 1, 6, 4, 3, 7, 8, 9, 11, 10]),
  (2061,[2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 11, 10]),
  (2062,[4, 2, 0, 1, 6, 5, 3, 7, 8, 9, 11, 10]),
  (2067,[0, 2, 5, 6, 1, 3, 4, 7, 8, 9, 11, 10]),
  (2069,[2, 4, 0, 6, 1, 3, 5, 7, 8, 9, 11, 10]),
  (2070,[4, 2, 0, 6, 1, 3, 5, 7, 8, 9, 11, 10])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_6 : List (ℕ×MaskRewire 12) := [
  (2073,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 11, 10]),
  (2074,[4, 2, 5, 1, 0, 6, 3, 7, 8, 9, 11, 10]),
  (2076,[4, 6, 0, 2, 1, 3, 5, 7, 8, 9, 11, 10]),
  (2083,[1, 2, 5, 4, 6, 0, 3, 7, 8, 9, 11, 10]),
  (2085,[1, 3, 0, 6, 4, 2, 5, 7, 8, 9, 11, 10]),
  (2086,[4, 2, 1, 5, 6, 0, 3, 7, 8, 9, 11, 10]),
  (2089,[2, 4, 5, 1, 6, 0, 3, 7, 8, 9, 11, 10])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_7 : List (ℕ×MaskRewire 12) := [
  (2090,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 11, 10]),
  (2092,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 11, 10]),
  (2097,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 11, 10]),
  (2098,[4, 2, 5, 6, 1, 0, 3, 7, 8, 9, 11, 10]),
  (2100,[4, 3, 0, 6, 1, 2, 5, 7, 8, 9, 11, 10]),
  (2104,[4, 6, 5, 1, 2, 0, 3, 7, 8, 9, 11, 10]),
  (2115,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 11, 10])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_8 : List (ℕ×MaskRewire 12) := [
  (2117,[2, 3, 0, 6, 5, 4, 1, 7, 8, 9, 11, 10]),
  (2118,[4, 2, 1, 5, 6, 3, 0, 7, 8, 9, 11, 10]),
  (2121,[2, 4, 5, 1, 6, 3, 0, 7, 8, 9, 11, 10]),
  (2122,[4, 2, 5, 1, 6, 3, 0, 7, 8, 9, 11, 10]),
  (2124,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 11, 10]),
  (2129,[2, 4, 5, 6, 1, 3, 0, 7, 8, 9, 11, 10]),
  (2130,[4, 2, 5, 6, 1, 3, 0, 7, 8, 9, 11, 10])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_9 : List (ℕ×MaskRewire 12) := [
  (2132,[4, 5, 2, 6, 1, 3, 0, 7, 8, 9, 11, 10]),
  (2136,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 11, 10]),
  (2145,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 11, 10]),
  (2146,[4, 2, 5, 3, 6, 0, 1, 7, 8, 9, 11, 10]),
  (2148,[4, 3, 0, 6, 5, 2, 1, 7, 8, 9, 11, 10]),
  (2152,[4, 3, 5, 1, 6, 0, 2, 7, 8, 9, 11, 10]),
  (2160,[4, 3, 5, 6, 1, 2, 0, 7, 8, 9, 11, 10])]
def cardinalityTwelveSevenTiedTripleTwoPeripheralWires3 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_0 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_1 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_2 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_3 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_4 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_5 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_6 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_7 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_8 ++ cardinalityTwelveSevenTiedTripleTwoPeripheralWires3_9
def cardinalityTwelveSevenTiedTripleTwoPeripheralFix4 : List (ℕ×Bool) := (cardinalityTwelveSevenTiedTripleTwoPeripheralWires3.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTiedTripleTwoPeripheralFix3
def cardinalityTwelveSevenTiedTripleTwoPeripheralFix5 : List (ℕ×Bool) := (1031,true) :: cardinalityTwelveSevenTiedTripleTwoPeripheralFix3
def cardinalityTwelveSevenTiedTripleTwoPeripheralFix6 : List (ℕ×Bool) := (3073,true) :: cardinalityTwelveSevenTiedTripleTwoPeripheralFix2
def cardinalityTwelveSevenTiedTripleTwoPeripheralFix7 : List (ℕ×Bool) := (7,true) :: cardinalityTwelveSevenTiedTripleTwoPeripheralFix1
def cardinalityTwelveSevenTiedTripleTwoPeripheralFix8 : List (ℕ×Bool) := (1027,true) :: cardinalityTwelveSevenTiedTripleTwoPeripheralFix0

end UnionClosedBoundary.FiniteMask
