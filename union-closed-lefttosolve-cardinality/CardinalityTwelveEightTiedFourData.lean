import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveEightTiedFourShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (4, 0)]
def cardinalityTwelveEightTiedFourSlots : ℕ := 1044388881413152506691752710716624382579964249047383780384233483283953907971548437330409861406439184862803595481780311363145047917784297492335081783587410311307003956440435960170539612098073331209240630029872907546833128287151561471978392254202156403413122705499743203277672408106070720473383176612752423943352835233242608349694804475546885407041729873541097217352880267464208919499610365662753608420323876617382065049114041461986025464834511175660616839004751587939730735175978111359675417430265691012203445718212460303167325793867851559771701646169238524570179400171781444191013900240578483563633885047770873747299060321049289988663185600741261837279553978818488467285837287453074771715779328147476835207711143174203375654310051096323997120707187554395587607567618755184906335001873244993812386318898368673721366135107808747697373432833586957899145268129275521917140399457758017274336855474000206201089302547183756931261907213219745192098184243621187642509982000121368935025202212881538173234767403747003577687812089575989325583450049403008654290794830040100758371726144151845301744445611127910138688395780032035659095290051319906518049030220380693275992388491624637282094758172863905006190181166465985476115161273125066739810887809
def cardinalityTwelveEightTiedFourFix0 : List (ℕ×Bool) := []
def cardinalityTwelveEightTiedFourWires0_0 : List (ℕ×MaskRewire 12) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires0_1 : List (ℕ×MaskRewire 12) := [
  (25,[0, 6, 7, 2, 1, 3, 4, 5, 8, 9, 10, 11]),
  (26,[6, 0, 7, 2, 1, 3, 4, 5, 8, 9, 10, 11]),
  (28,[7, 6, 0, 2, 1, 3, 4, 5, 8, 9, 10, 11]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (41,[0, 6, 7, 1, 4, 2, 3, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires0_2 : List (ℕ×MaskRewire 12) := [
  (42,[5, 0, 7, 2, 3, 1, 4, 6, 8, 9, 10, 11]),
  (44,[5, 6, 0, 2, 3, 1, 4, 7, 8, 9, 10, 11]),
  (49,[0, 6, 7, 3, 1, 2, 4, 5, 8, 9, 10, 11]),
  (50,[6, 0, 7, 3, 1, 2, 4, 5, 8, 9, 10, 11]),
  (52,[7, 6, 0, 3, 1, 2, 4, 5, 8, 9, 10, 11]),
  (56,[3, 6, 7, 0, 1, 2, 4, 5, 8, 9, 10, 11]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires0_3 : List (ℕ×MaskRewire 12) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (73,[0, 6, 7, 2, 4, 5, 1, 3, 8, 9, 10, 11]),
  (74,[5, 0, 6, 2, 3, 4, 1, 7, 8, 9, 10, 11]),
  (76,[5, 6, 0, 2, 3, 4, 1, 7, 8, 9, 10, 11]),
  (81,[0, 6, 7, 3, 2, 5, 1, 4, 8, 9, 10, 11]),
  (82,[5, 0, 6, 3, 2, 4, 1, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires0_4 : List (ℕ×MaskRewire 12) := [
  (84,[5, 6, 0, 3, 2, 4, 1, 7, 8, 9, 10, 11]),
  (88,[4, 6, 7, 2, 1, 3, 0, 5, 8, 9, 10, 11]),
  (97,[0, 6, 7, 3, 4, 2, 1, 5, 8, 9, 10, 11]),
  (98,[6, 0, 7, 3, 4, 2, 1, 5, 8, 9, 10, 11]),
  (100,[7, 6, 0, 3, 4, 2, 1, 5, 8, 9, 10, 11]),
  (104,[3, 6, 7, 0, 4, 2, 1, 5, 8, 9, 10, 11]),
  (112,[4, 6, 7, 3, 0, 2, 1, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires0_5 : List (ℕ×MaskRewire 12) := [
  (131,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10, 11]),
  (133,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11]),
  (134,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11]),
  (137,[0, 3, 7, 1, 4, 5, 6, 2, 8, 9, 10, 11]),
  (138,[3, 1, 7, 0, 4, 5, 6, 2, 8, 9, 10, 11]),
  (140,[5, 6, 1, 2, 7, 3, 4, 0, 8, 9, 10, 11]),
  (145,[0, 4, 7, 3, 1, 5, 6, 2, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires0_6 : List (ℕ×MaskRewire 12) := [
  (146,[4, 1, 7, 3, 0, 5, 6, 2, 8, 9, 10, 11]),
  (148,[5, 6, 2, 7, 1, 3, 4, 0, 8, 9, 10, 11]),
  (152,[5, 6, 7, 2, 1, 3, 4, 0, 8, 9, 10, 11]),
  (161,[0, 5, 7, 3, 4, 1, 6, 2, 8, 9, 10, 11]),
  (162,[5, 1, 7, 3, 4, 0, 6, 2, 8, 9, 10, 11]),
  (164,[5, 6, 2, 7, 3, 1, 4, 0, 8, 9, 10, 11]),
  (168,[5, 6, 7, 2, 3, 1, 4, 0, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires0_7 : List (ℕ×MaskRewire 12) := [
  (176,[5, 6, 7, 3, 1, 2, 4, 0, 8, 9, 10, 11]),
  (193,[0, 6, 7, 3, 4, 5, 1, 2, 8, 9, 10, 11]),
  (194,[6, 1, 7, 3, 4, 5, 0, 2, 8, 9, 10, 11]),
  (196,[7, 6, 0, 3, 4, 5, 1, 2, 8, 9, 10, 11]),
  (200,[3, 6, 7, 0, 4, 5, 1, 2, 8, 9, 10, 11]),
  (208,[4, 6, 7, 3, 0, 5, 1, 2, 8, 9, 10, 11]),
  (224,[5, 6, 7, 3, 4, 0, 1, 2, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightTiedFourWires0_0 ++ cardinalityTwelveEightTiedFourWires0_1 ++ cardinalityTwelveEightTiedFourWires0_2 ++ cardinalityTwelveEightTiedFourWires0_3 ++ cardinalityTwelveEightTiedFourWires0_4 ++ cardinalityTwelveEightTiedFourWires0_5 ++ cardinalityTwelveEightTiedFourWires0_6 ++ cardinalityTwelveEightTiedFourWires0_7
def cardinalityTwelveEightTiedFourFix1 : List (ℕ×Bool) := (cardinalityTwelveEightTiedFourWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveEightTiedFourFix0
def cardinalityTwelveEightTiedFourWires1_0 : List (ℕ×MaskRewire 12) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (27,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (29,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (30,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (39,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (43,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1_1 : List (ℕ×MaskRewire 12) := [
  (45,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (46,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (51,[0, 1, 6, 7, 2, 3, 4, 5, 8, 9, 10, 11]),
  (53,[0, 6, 1, 7, 2, 3, 4, 5, 8, 9, 10, 11]),
  (54,[6, 1, 0, 7, 2, 3, 4, 5, 8, 9, 10, 11]),
  (57,[0, 7, 6, 1, 2, 3, 4, 5, 8, 9, 10, 11]),
  (58,[7, 1, 6, 0, 2, 3, 4, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1_2 : List (ℕ×MaskRewire 12) := [
  (60,[4, 5, 3, 0, 1, 2, 7, 6, 8, 9, 10, 11]),
  (71,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (75,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (77,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (78,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (83,[0, 1, 6, 7, 3, 5, 2, 4, 8, 9, 10, 11]),
  (85,[0, 5, 3, 6, 2, 7, 1, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1_3 : List (ℕ×MaskRewire 12) := [
  (86,[5, 0, 3, 6, 2, 7, 1, 4, 8, 9, 10, 11]),
  (89,[0, 5, 6, 3, 2, 7, 1, 4, 8, 9, 10, 11]),
  (90,[5, 0, 6, 3, 2, 7, 1, 4, 8, 9, 10, 11]),
  (92,[6, 5, 0, 3, 2, 7, 1, 4, 8, 9, 10, 11]),
  (99,[0, 1, 6, 7, 4, 3, 2, 5, 8, 9, 10, 11]),
  (101,[0, 6, 1, 7, 4, 3, 2, 5, 8, 9, 10, 11]),
  (102,[6, 1, 0, 7, 4, 3, 2, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1_4 : List (ℕ×MaskRewire 12) := [
  (105,[0, 7, 6, 1, 4, 3, 2, 5, 8, 9, 10, 11]),
  (106,[7, 1, 6, 0, 4, 3, 2, 5, 8, 9, 10, 11]),
  (108,[4, 5, 3, 0, 7, 2, 1, 6, 8, 9, 10, 11]),
  (113,[0, 4, 6, 7, 1, 3, 2, 5, 8, 9, 10, 11]),
  (114,[4, 1, 6, 7, 0, 3, 2, 5, 8, 9, 10, 11]),
  (116,[7, 5, 3, 6, 2, 0, 1, 4, 8, 9, 10, 11]),
  (120,[7, 5, 6, 3, 2, 0, 1, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1_5 : List (ℕ×MaskRewire 12) := [
  (135,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11]),
  (139,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10, 11]),
  (141,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11]),
  (142,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11]),
  (147,[0, 1, 4, 7, 2, 5, 6, 3, 8, 9, 10, 11]),
  (149,[0, 4, 2, 7, 1, 5, 6, 3, 8, 9, 10, 11]),
  (150,[4, 1, 2, 7, 0, 5, 6, 3, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1_6 : List (ℕ×MaskRewire 12) := [
  (153,[0, 5, 6, 3, 2, 7, 4, 1, 8, 9, 10, 11]),
  (154,[5, 0, 6, 3, 2, 7, 4, 1, 8, 9, 10, 11]),
  (156,[6, 5, 0, 3, 2, 7, 4, 1, 8, 9, 10, 11]),
  (163,[0, 1, 5, 7, 4, 2, 6, 3, 8, 9, 10, 11]),
  (165,[0, 5, 2, 7, 4, 1, 6, 3, 8, 9, 10, 11]),
  (166,[5, 1, 2, 7, 4, 0, 6, 3, 8, 9, 10, 11]),
  (169,[0, 5, 6, 2, 7, 3, 4, 1, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1_7 : List (ℕ×MaskRewire 12) := [
  (170,[4, 3, 5, 1, 7, 2, 6, 0, 8, 9, 10, 11]),
  (172,[4, 5, 3, 1, 7, 2, 6, 0, 8, 9, 10, 11]),
  (177,[0, 5, 6, 7, 2, 3, 4, 1, 8, 9, 10, 11]),
  (178,[5, 1, 6, 7, 2, 3, 4, 0, 8, 9, 10, 11]),
  (180,[6, 5, 0, 7, 2, 3, 4, 1, 8, 9, 10, 11]),
  (184,[7, 5, 6, 0, 2, 3, 4, 1, 8, 9, 10, 11]),
  (195,[0, 1, 6, 7, 4, 5, 2, 3, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1_8 : List (ℕ×MaskRewire 12) := [
  (197,[0, 6, 2, 7, 4, 5, 1, 3, 8, 9, 10, 11]),
  (198,[6, 1, 2, 7, 4, 5, 0, 3, 8, 9, 10, 11]),
  (201,[0, 7, 6, 1, 4, 5, 2, 3, 8, 9, 10, 11]),
  (202,[7, 1, 6, 0, 4, 5, 2, 3, 8, 9, 10, 11]),
  (204,[4, 5, 3, 2, 6, 7, 1, 0, 8, 9, 10, 11]),
  (209,[0, 4, 6, 7, 1, 5, 2, 3, 8, 9, 10, 11]),
  (210,[4, 1, 6, 7, 0, 5, 2, 3, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1_9 : List (ℕ×MaskRewire 12) := [
  (212,[4, 5, 3, 6, 2, 7, 1, 0, 8, 9, 10, 11]),
  (216,[4, 5, 6, 3, 2, 7, 0, 1, 8, 9, 10, 11]),
  (225,[0, 5, 6, 7, 4, 1, 2, 3, 8, 9, 10, 11]),
  (226,[5, 1, 6, 7, 4, 0, 2, 3, 8, 9, 10, 11]),
  (228,[4, 5, 3, 6, 7, 2, 1, 0, 8, 9, 10, 11]),
  (232,[4, 5, 6, 3, 7, 2, 1, 0, 8, 9, 10, 11]),
  (240,[4, 5, 6, 7, 2, 3, 0, 1, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightTiedFourWires1_0 ++ cardinalityTwelveEightTiedFourWires1_1 ++ cardinalityTwelveEightTiedFourWires1_2 ++ cardinalityTwelveEightTiedFourWires1_3 ++ cardinalityTwelveEightTiedFourWires1_4 ++ cardinalityTwelveEightTiedFourWires1_5 ++ cardinalityTwelveEightTiedFourWires1_6 ++ cardinalityTwelveEightTiedFourWires1_7 ++ cardinalityTwelveEightTiedFourWires1_8 ++ cardinalityTwelveEightTiedFourWires1_9
def cardinalityTwelveEightTiedFourFix2 : List (ℕ×Bool) := (cardinalityTwelveEightTiedFourWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveEightTiedFourFix1
def cardinalityTwelveEightTiedFourFix3 : List (ℕ×Bool) := (15,true) :: cardinalityTwelveEightTiedFourFix1
def cardinalityTwelveEightTiedFourFix4 : List (ℕ×Bool) := (7,true) :: cardinalityTwelveEightTiedFourFix0
def cardinalityTwelveEightTiedFourWires4_0 : List (ℕ×MaskRewire 12) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (42,[2, 0, 1, 4, 6, 3, 7, 5, 8, 9, 10, 11]),
  (44,[2, 1, 0, 3, 7, 4, 6, 5, 8, 9, 10, 11]),
  (49,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires4_1 : List (ℕ×MaskRewire 12) := [
  (50,[2, 0, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (52,[2, 1, 0, 6, 3, 4, 7, 5, 8, 9, 10, 11]),
  (73,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (74,[2, 0, 1, 4, 6, 7, 3, 5, 8, 9, 10, 11]),
  (76,[2, 1, 0, 4, 7, 6, 3, 5, 8, 9, 10, 11]),
  (81,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (82,[2, 0, 1, 6, 4, 7, 3, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires4_2 : List (ℕ×MaskRewire 12) := [
  (84,[2, 1, 0, 6, 4, 7, 3, 5, 8, 9, 10, 11]),
  (97,[0, 1, 2, 6, 7, 4, 3, 5, 8, 9, 10, 11]),
  (98,[1, 0, 2, 6, 7, 4, 3, 5, 8, 9, 10, 11]),
  (100,[2, 1, 0, 6, 7, 4, 3, 5, 8, 9, 10, 11]),
  (137,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (138,[1, 0, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (140,[2, 1, 0, 3, 7, 5, 6, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires4_3 : List (ℕ×MaskRewire 12) := [
  (145,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11]),
  (146,[2, 0, 1, 6, 4, 7, 5, 3, 8, 9, 10, 11]),
  (148,[2, 1, 0, 6, 4, 7, 5, 3, 8, 9, 10, 11]),
  (161,[0, 1, 2, 5, 7, 3, 6, 4, 8, 9, 10, 11]),
  (162,[2, 0, 1, 6, 7, 4, 5, 3, 8, 9, 10, 11]),
  (164,[2, 1, 0, 6, 7, 4, 5, 3, 8, 9, 10, 11]),
  (193,[0, 1, 2, 6, 7, 5, 3, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires4_4 : List (ℕ×MaskRewire 12) := [
  (194,[1, 0, 2, 6, 7, 5, 3, 4, 8, 9, 10, 11]),
  (196,[2, 1, 0, 6, 7, 5, 3, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedFourWires4 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightTiedFourWires4_0 ++ cardinalityTwelveEightTiedFourWires4_1 ++ cardinalityTwelveEightTiedFourWires4_2 ++ cardinalityTwelveEightTiedFourWires4_3 ++ cardinalityTwelveEightTiedFourWires4_4
def cardinalityTwelveEightTiedFourFix5 : List (ℕ×Bool) := (cardinalityTwelveEightTiedFourWires4.map (fun p => (p.1,false))) ++ cardinalityTwelveEightTiedFourFix4
def cardinalityTwelveEightTiedFourFix6 : List (ℕ×Bool) := (25,true) :: cardinalityTwelveEightTiedFourFix4

end UnionClosedBoundary.FiniteMask
