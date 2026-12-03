import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTwoPairsPeripheralShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (2, 1)]
def cardinalityTwelveSevenTwoPairsPeripheralSlots : ℕ := 1044388881413152506691752710716624382576895065971976858589353558325762581703577373116209554844030401765265841639446656722284953831493786551191747038796329640550124263895999995195306242893306691360165672640362320721651682498218912705115253937752810016335848159227733551872076488706189010357492344792923491130137463242696808475563881157113645961891576127938003246670450089515590863738827070854917463493447100592727175997370232207151763974798135296904729589060674636527096232184827026108819111450694945779044349302701950146216968405489853991898669449254545362729704807384256920164683778565388765545825346547160702668680016896375994235504038709215522289130216678036563976602849996726010342330258010230560642260870493439291839097525251400484925800536849263243443018317357927990657887723606591793360585416702682793851459649948241666293315744911019516103450521337483350164588896172306330429280580328062459056934174166036254007618228720039721653466459663816202156544267056793622918176652633044061365023892696603552582233917331122086882464086664731029146118946202339522967786341216601681520803684643258070002862737009882477129680916380098179457417211134505185768312936174472399069772732089576663876556543768789499721806852347425577233174554753
def cardinalityTwelveSevenTwoPairsPeripheralFix0 : List (ℕ×Bool) := []
def cardinalityTwelveSevenTwoPairsPeripheralWires0_0 : List (ℕ×MaskRewire 12) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires0_1 : List (ℕ×MaskRewire 12) := [
  (25,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (26,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (28,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (41,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires0_2 : List (ℕ×MaskRewire 12) := [
  (42,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (44,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (49,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (50,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (52,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (56,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires0_3 : List (ℕ×MaskRewire 12) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (73,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (74,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (76,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (81,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (82,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires0_4 : List (ℕ×MaskRewire 12) := [
  (84,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (88,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (97,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (98,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (100,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (104,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (112,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires0_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires0_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires0_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires0_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires0_4
def cardinalityTwelveSevenTwoPairsPeripheralFix1 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix0
def cardinalityTwelveSevenTwoPairsPeripheralWires1_0 : List (ℕ×MaskRewire 12) := [
  (2051,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2053,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2054,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2057,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2058,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2060,[5, 6, 1, 0, 2, 3, 4, 7, 8, 9, 10, 11]),
  (2065,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires1_1 : List (ℕ×MaskRewire 12) := [
  (2066,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (2068,[5, 6, 0, 3, 1, 2, 4, 7, 8, 9, 10, 11]),
  (2072,[5, 6, 2, 0, 1, 3, 4, 7, 8, 9, 10, 11]),
  (2081,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (2082,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (2084,[5, 6, 1, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (2088,[5, 6, 2, 1, 4, 0, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires1_2 : List (ℕ×MaskRewire 12) := [
  (2096,[5, 6, 2, 3, 1, 0, 4, 7, 8, 9, 10, 11]),
  (2113,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (2114,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (2116,[2, 6, 0, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (2120,[3, 6, 2, 0, 4, 5, 1, 7, 8, 9, 10, 11]),
  (2128,[4, 6, 2, 3, 0, 5, 1, 7, 8, 9, 10, 11]),
  (2144,[5, 6, 2, 3, 4, 0, 1, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires1_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires1_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires1_2
def cardinalityTwelveSevenTwoPairsPeripheralFix2 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix1
def cardinalityTwelveSevenTwoPairsPeripheralWires2_0 : List (ℕ×MaskRewire 12) := [
  (385,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (386,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (388,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (392,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (400,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (416,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (448,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires2 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires2_0
def cardinalityTwelveSevenTwoPairsPeripheralFix3 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires2.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix2
def cardinalityTwelveSevenTwoPairsPeripheralWires3_0 : List (ℕ×MaskRewire 12) := [
  (3584,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires3 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires3_0
def cardinalityTwelveSevenTwoPairsPeripheralFix4 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires3.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix3
def cardinalityTwelveSevenTwoPairsPeripheralWires4_0 : List (ℕ×MaskRewire 12) := [
  (2432,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires4 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires4_0
def cardinalityTwelveSevenTwoPairsPeripheralFix5 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires4.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix4
def cardinalityTwelveSevenTwoPairsPeripheralWires5_0 : List (ℕ×MaskRewire 12) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (27,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (29,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (30,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (39,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (43,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires5_1 : List (ℕ×MaskRewire 12) := [
  (45,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (46,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (51,[0, 1, 5, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (53,[0, 5, 1, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (54,[5, 1, 0, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (57,[0, 6, 5, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (58,[6, 1, 5, 0, 3, 2, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires5_2 : List (ℕ×MaskRewire 12) := [
  (60,[5, 6, 0, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (71,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (75,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (77,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (78,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (83,[0, 1, 4, 6, 2, 5, 3, 7, 8, 9, 10, 11]),
  (85,[0, 4, 2, 6, 1, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires5_3 : List (ℕ×MaskRewire 12) := [
  (86,[4, 1, 2, 6, 0, 5, 3, 7, 8, 9, 10, 11]),
  (89,[0, 6, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (90,[6, 0, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (92,[5, 6, 0, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (99,[0, 1, 5, 6, 4, 2, 3, 7, 8, 9, 10, 11]),
  (101,[0, 5, 2, 6, 4, 1, 3, 7, 8, 9, 10, 11]),
  (102,[5, 1, 2, 6, 4, 0, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires5_4 : List (ℕ×MaskRewire 12) := [
  (105,[0, 6, 5, 1, 4, 2, 3, 7, 8, 9, 10, 11]),
  (106,[6, 1, 5, 0, 4, 2, 3, 7, 8, 9, 10, 11]),
  (108,[5, 6, 0, 1, 4, 3, 2, 7, 8, 9, 10, 11]),
  (113,[0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11]),
  (114,[4, 1, 5, 6, 0, 2, 3, 7, 8, 9, 10, 11]),
  (116,[5, 6, 0, 4, 3, 1, 2, 7, 8, 9, 10, 11]),
  (120,[4, 6, 5, 1, 3, 2, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires5 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires5_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires5_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires5_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires5_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires5_4
def cardinalityTwelveSevenTwoPairsPeripheralFix6 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires5.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix5
def cardinalityTwelveSevenTwoPairsPeripheralWires6_0 : List (ℕ×MaskRewire 12) := [
  (2055,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2059,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2061,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2062,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2067,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (2069,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (2070,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires6_1 : List (ℕ×MaskRewire 12) := [
  (2073,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (2074,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (2076,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (2083,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (2085,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (2086,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (2089,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires6_2 : List (ℕ×MaskRewire 12) := [
  (2090,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (2092,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (2097,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (2098,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (2100,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (2104,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (2115,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires6_3 : List (ℕ×MaskRewire 12) := [
  (2117,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (2118,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (2121,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (2122,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (2124,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (2129,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (2130,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires6_4 : List (ℕ×MaskRewire 12) := [
  (2132,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (2136,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (2145,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (2146,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (2148,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (2152,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (2160,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires6 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires6_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires6_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires6_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires6_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires6_4
def cardinalityTwelveSevenTwoPairsPeripheralFix7 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires6.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix6
def cardinalityTwelveSevenTwoPairsPeripheralWires7_0 : List (ℕ×MaskRewire 12) := [
  (391,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (395,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (397,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (398,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (403,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (405,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (406,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires7_1 : List (ℕ×MaskRewire 12) := [
  (409,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (410,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (412,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (419,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (421,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (422,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (425,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires7_2 : List (ℕ×MaskRewire 12) := [
  (426,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (428,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (433,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (434,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (436,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (440,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (451,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires7_3 : List (ℕ×MaskRewire 12) := [
  (453,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (454,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (457,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (458,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (460,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (465,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (466,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires7_4 : List (ℕ×MaskRewire 12) := [
  (468,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (472,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (481,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (482,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (484,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (488,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (496,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires7 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires7_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires7_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires7_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires7_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires7_4
def cardinalityTwelveSevenTwoPairsPeripheralFix8 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires7.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix7
def cardinalityTwelveSevenTwoPairsPeripheralWires8_0 : List (ℕ×MaskRewire 12) := [
  (399,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (407,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (411,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (413,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (414,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (423,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (427,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires8_1 : List (ℕ×MaskRewire 12) := [
  (429,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (430,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (435,[0, 1, 5, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (437,[0, 5, 1, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (438,[5, 1, 0, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (441,[0, 6, 5, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (442,[6, 1, 5, 0, 3, 2, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires8_2 : List (ℕ×MaskRewire 12) := [
  (444,[5, 6, 0, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (455,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (459,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (461,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (462,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (467,[0, 1, 4, 6, 2, 5, 3, 7, 8, 9, 10, 11]),
  (469,[0, 4, 2, 6, 1, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires8_3 : List (ℕ×MaskRewire 12) := [
  (470,[4, 1, 2, 6, 0, 5, 3, 7, 8, 9, 10, 11]),
  (473,[0, 6, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (474,[6, 0, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (476,[5, 6, 0, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (483,[0, 1, 5, 6, 4, 2, 3, 7, 8, 9, 10, 11]),
  (485,[0, 5, 2, 6, 4, 1, 3, 7, 8, 9, 10, 11]),
  (486,[5, 1, 2, 6, 4, 0, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires8_4 : List (ℕ×MaskRewire 12) := [
  (489,[0, 6, 5, 1, 4, 2, 3, 7, 8, 9, 10, 11]),
  (490,[6, 1, 5, 0, 4, 2, 3, 7, 8, 9, 10, 11]),
  (492,[5, 6, 0, 1, 4, 3, 2, 7, 8, 9, 10, 11]),
  (497,[0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11]),
  (498,[4, 1, 5, 6, 0, 2, 3, 7, 8, 9, 10, 11]),
  (500,[5, 6, 0, 4, 3, 1, 2, 7, 8, 9, 10, 11]),
  (504,[4, 6, 5, 1, 3, 2, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires8 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires8_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires8_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires8_2 ++ cardinalityTwelveSevenTwoPairsPeripheralWires8_3 ++ cardinalityTwelveSevenTwoPairsPeripheralWires8_4
def cardinalityTwelveSevenTwoPairsPeripheralFix9 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires8.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix8
def cardinalityTwelveSevenTwoPairsPeripheralFix10 : List (ℕ×Bool) := (399,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix8
def cardinalityTwelveSevenTwoPairsPeripheralFix11 : List (ℕ×Bool) := (391,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix7
def cardinalityTwelveSevenTwoPairsPeripheralFix12 : List (ℕ×Bool) := (2055,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix6
def cardinalityTwelveSevenTwoPairsPeripheralFix13 : List (ℕ×Bool) := (15,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix5
def cardinalityTwelveSevenTwoPairsPeripheralWires13_0 : List (ℕ×MaskRewire 12) := [
  (51,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (53,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (54,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (57,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (58,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (60,[2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11]),
  (83,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires13_1 : List (ℕ×MaskRewire 12) := [
  (85,[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (86,[2, 1, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (89,[0, 3, 2, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (90,[3, 1, 2, 0, 4, 6, 5, 7, 8, 9, 10, 11]),
  (92,[2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (99,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (101,[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires13_2 : List (ℕ×MaskRewire 12) := [
  (102,[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (105,[0, 3, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (106,[3, 0, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (108,[2, 3, 0, 1, 6, 4, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires13 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires13_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires13_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires13_2
def cardinalityTwelveSevenTwoPairsPeripheralFix14 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires13.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix13
def cardinalityTwelveSevenTwoPairsPeripheralWires14_0 : List (ℕ×MaskRewire 12) := [
  (403,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (405,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (406,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (409,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (410,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (412,[2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (419,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires14_1 : List (ℕ×MaskRewire 12) := [
  (421,[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (422,[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (425,[0, 3, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (426,[3, 0, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (428,[2, 3, 0, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (451,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (453,[0, 2, 1, 3, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires14_2 : List (ℕ×MaskRewire 12) := [
  (454,[2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (457,[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]),
  (458,[3, 1, 2, 0, 6, 5, 4, 7, 8, 9, 10, 11]),
  (460,[2, 3, 0, 1, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires14 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires14_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires14_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires14_2
def cardinalityTwelveSevenTwoPairsPeripheralFix15 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires14.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix14
def cardinalityTwelveSevenTwoPairsPeripheralFix16 : List (ℕ×Bool) := (403,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix14
def cardinalityTwelveSevenTwoPairsPeripheralFix17 : List (ℕ×Bool) := (51,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix13
def cardinalityTwelveSevenTwoPairsPeripheralFix18 : List (ℕ×Bool) := (2432,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix4
def cardinalityTwelveSevenTwoPairsPeripheralFix19 : List (ℕ×Bool) := (3584,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix3
def cardinalityTwelveSevenTwoPairsPeripheralFix20 : List (ℕ×Bool) := (385,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix2
def cardinalityTwelveSevenTwoPairsPeripheralFix21 : List (ℕ×Bool) := (2051,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix1
def cardinalityTwelveSevenTwoPairsPeripheralFix22 : List (ℕ×Bool) := (7,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix0
def cardinalityTwelveSevenTwoPairsPeripheralWires22_0 : List (ℕ×MaskRewire 12) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (42,[2, 0, 1, 4, 5, 3, 6, 7, 8, 9, 10, 11]),
  (44,[2, 1, 0, 4, 6, 3, 5, 7, 8, 9, 10, 11]),
  (49,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires22_1 : List (ℕ×MaskRewire 12) := [
  (50,[2, 0, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (52,[2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (73,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (74,[1, 0, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (76,[2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (81,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (82,[2, 0, 1, 5, 4, 6, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires22_2 : List (ℕ×MaskRewire 12) := [
  (84,[2, 1, 0, 5, 3, 6, 4, 7, 8, 9, 10, 11]),
  (97,[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (98,[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (100,[2, 1, 0, 5, 6, 3, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires22 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires22_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires22_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires22_2
def cardinalityTwelveSevenTwoPairsPeripheralFix23 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires22.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix22
def cardinalityTwelveSevenTwoPairsPeripheralWires23_0 : List (ℕ×MaskRewire 12) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 2, 1, 6, 3, 5, 4, 7, 8, 9, 10, 11]),
  (22,[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 10, 11]),
  (35,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires23_1 : List (ℕ×MaskRewire 12) := [
  (37,[0, 2, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (38,[2, 0, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (67,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (69,[0, 2, 1, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (70,[2, 1, 0, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires23 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires23_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires23_1
def cardinalityTwelveSevenTwoPairsPeripheralFix24 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires23.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix23
def cardinalityTwelveSevenTwoPairsPeripheralWires24_0 : List (ℕ×MaskRewire 12) := [
  (2057,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2058,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2060,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2065,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (2066,[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 10, 11]),
  (2068,[2, 1, 0, 6, 3, 5, 4, 7, 8, 9, 10, 11]),
  (2081,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires24_1 : List (ℕ×MaskRewire 12) := [
  (2082,[2, 0, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (2084,[2, 1, 0, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (2113,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (2114,[1, 0, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (2116,[2, 1, 0, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires24 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires24_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires24_1
def cardinalityTwelveSevenTwoPairsPeripheralFix25 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires24.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix24
def cardinalityTwelveSevenTwoPairsPeripheralWires25_0 : List (ℕ×MaskRewire 12) := [
  (2072,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2088,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (2096,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (2120,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (2128,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (2144,[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires25 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires25_0
def cardinalityTwelveSevenTwoPairsPeripheralFix26 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires25.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix25
def cardinalityTwelveSevenTwoPairsPeripheralWires26_0 : List (ℕ×MaskRewire 12) := [
  (56,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (88,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (104,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (112,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires26 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires26_0
def cardinalityTwelveSevenTwoPairsPeripheralFix27 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires26.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix26
def cardinalityTwelveSevenTwoPairsPeripheralWires27_0 : List (ℕ×MaskRewire 12) := [
  (392,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (400,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (416,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (448,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires27 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires27_0
def cardinalityTwelveSevenTwoPairsPeripheralFix28 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires27.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix27
def cardinalityTwelveSevenTwoPairsPeripheralWires28_0 : List (ℕ×MaskRewire 12) := [
  (385,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (386,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (388,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires28 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires28_0
def cardinalityTwelveSevenTwoPairsPeripheralFix29 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires28.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix28
def cardinalityTwelveSevenTwoPairsPeripheralWires29_0 : List (ℕ×MaskRewire 12) := [
  (2432,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires29 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires29_0
def cardinalityTwelveSevenTwoPairsPeripheralFix30 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires29.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix29
def cardinalityTwelveSevenTwoPairsPeripheralWires30_0 : List (ℕ×MaskRewire 12) := [
  (3584,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires30 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires30_0
def cardinalityTwelveSevenTwoPairsPeripheralFix31 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires30.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix30
def cardinalityTwelveSevenTwoPairsPeripheralWires31_0 : List (ℕ×MaskRewire 12) := [
  (27,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (29,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (30,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (43,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (45,[0, 2, 1, 4, 6, 3, 5, 7, 8, 9, 10, 11]),
  (46,[2, 0, 1, 4, 5, 3, 6, 7, 8, 9, 10, 11]),
  (51,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires31_1 : List (ℕ×MaskRewire 12) := [
  (53,[0, 2, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (54,[2, 0, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (75,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (77,[0, 2, 1, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (78,[2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (83,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (85,[0, 2, 1, 5, 3, 6, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires31_2 : List (ℕ×MaskRewire 12) := [
  (86,[2, 0, 1, 5, 4, 6, 3, 7, 8, 9, 10, 11]),
  (99,[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (101,[0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (102,[2, 1, 0, 5, 6, 3, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveSevenTwoPairsPeripheralWires31 : List (ℕ×MaskRewire 12) := cardinalityTwelveSevenTwoPairsPeripheralWires31_0 ++ cardinalityTwelveSevenTwoPairsPeripheralWires31_1 ++ cardinalityTwelveSevenTwoPairsPeripheralWires31_2
def cardinalityTwelveSevenTwoPairsPeripheralFix32 : List (ℕ×Bool) := (cardinalityTwelveSevenTwoPairsPeripheralWires31.map (fun p => (p.1,false))) ++ cardinalityTwelveSevenTwoPairsPeripheralFix31
def cardinalityTwelveSevenTwoPairsPeripheralFix33 : List (ℕ×Bool) := (27,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix31
def cardinalityTwelveSevenTwoPairsPeripheralFix34 : List (ℕ×Bool) := (3584,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix30
def cardinalityTwelveSevenTwoPairsPeripheralFix35 : List (ℕ×Bool) := (2432,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix29
def cardinalityTwelveSevenTwoPairsPeripheralFix36 : List (ℕ×Bool) := (385,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix28
def cardinalityTwelveSevenTwoPairsPeripheralFix37 : List (ℕ×Bool) := (392,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix27
def cardinalityTwelveSevenTwoPairsPeripheralFix38 : List (ℕ×Bool) := (56,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix26
def cardinalityTwelveSevenTwoPairsPeripheralFix39 : List (ℕ×Bool) := (2072,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix25
def cardinalityTwelveSevenTwoPairsPeripheralFix40 : List (ℕ×Bool) := (2057,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix24
def cardinalityTwelveSevenTwoPairsPeripheralFix41 : List (ℕ×Bool) := (11,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix23
def cardinalityTwelveSevenTwoPairsPeripheralFix42 : List (ℕ×Bool) := (25,true) :: cardinalityTwelveSevenTwoPairsPeripheralFix22

end UnionClosedBoundary.FiniteMask
