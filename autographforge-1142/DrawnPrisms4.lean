import AttachmentDrawing
import PortablePrisms
import SmallCubic
import CubicGraft
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

namespace CubicAttachment
namespace DrawnPrisms
open Finset PlanarCertificates PlaneDiagram
set_option maxHeartbeats 60000000
set_option maxRecDepth 32000

namespace sub13
abbrev K := Prisms.p13
abbrev V := Fin 33
private def coords : V → ℤ×ℤ := ![(-1955, 498),(1942, 494),(5545, 1987),(8306, 4740),(9792, 8371),(9801, 12257),(8296, 15871),(5544, 18641),(1931, 20113),(-1962, 20101),(-5560, 18631),(-8308, 15852),(-9812, 12261),(-9814, 8368),(-8300, 4768),(-5549, 1996),(-968, 5424),(975, 5391),(2780, 6169),(4177, 7526),(4912, 9347),(4923, 11271),(4165, 13094),(2792, 14456),(973, 15204),(-984, 15225),(-2776, 14461),(-4154, 13095),(-4908, 11301),(-4907, 9337),(-4169, 7546),(-2767, 6166),(0, 0)]
private def endpoint : Fin 49 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 10),(10, 11),(11, 12),(12, 13),(13, 14),(14, 15),(15, 0),(16, 17),(17, 18),(18, 19),(19, 20),(20, 21),(21, 22),(22, 23),(23, 24),(24, 25),(25, 26),(26, 27),(27, 28),(28, 29),(29, 30),(30, 31),(31, 16),(0, 16),(1, 17),(2, 18),(3, 19),(4, 20),(5, 21),(6, 22),(7, 23),(8, 24),(9, 25),(10, 26),(11, 27),(12, 28),(13, 29),(14, 30),(15, 31),(0, 32),(1, 32)]
private def lookup (a b : V) : Fin 49 :=
  ((List.finRange 49).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
private def covers (a b : V) : Bool :=
  !(K.bit a b) || (endpoint (lookup a b) == (a,b)) || (endpoint (lookup a b) == (b,a))
private theorem cover_check : ∀ a b : V, covers a b = true := by decide
private theorem cover (a b : V) (h : K.G.Adj a b) :
    ∃ i,endpoint i=(a,b) ∨ endpoint i=(b,a) := by
  refine ⟨lookup a b,?_⟩
  have H := cover_check a b
  change K.bit a b=true at h
  simpa [covers,h] using H
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i → zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit K :=
  attachedOfInteger K coords endpoint cover distinct unique nondeg sep inj (by decide)
    (by decide) (by decide)
#print axioms drawn
end sub13

namespace sub14
abbrev K := Prisms.p14
abbrev V := Fin 35
private def coords : V → ℤ×ℤ := ![(-1851, 519),(1850, 495),(5261, 1824),(7978, 4287),(9626, 7592),(9966, 11257),(8957, 14774),(6733, 17714),(3612, 19656),(-4, 20333),(-3592, 19674),(-6724, 17709),(-8962, 14802),(-9960, 11242),(-9638, 7577),(-7993, 4321),(-5263, 1809),(-934, 5412),(912, 5419),(2637, 6096),(3998, 7335),(4795, 8948),(4996, 10808),(4496, 12578),(3371, 14016),(1792, 15003),(12, 15322),(-1809, 15000),(-3349, 14018),(-4465, 12556),(-4967, 10787),(-4823, 8948),(-4005, 7314),(-2635, 6066),(0, 0)]
private def endpoint : Fin 52 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 10),(10, 11),(11, 12),(12, 13),(13, 14),(14, 15),(15, 16),(16, 0),(17, 18),(18, 19),(19, 20),(20, 21),(21, 22),(22, 23),(23, 24),(24, 25),(25, 26),(26, 27),(27, 28),(28, 29),(29, 30),(30, 31),(31, 32),(32, 33),(33, 17),(0, 17),(1, 18),(2, 19),(3, 20),(4, 21),(5, 22),(6, 23),(7, 24),(8, 25),(9, 26),(10, 27),(11, 28),(12, 29),(13, 30),(14, 31),(15, 32),(16, 33),(0, 34),(1, 34)]
private def lookup (a b : V) : Fin 52 :=
  ((List.finRange 52).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
private def covers (a b : V) : Bool :=
  !(K.bit a b) || (endpoint (lookup a b) == (a,b)) || (endpoint (lookup a b) == (b,a))
private theorem cover_check : ∀ a b : V, covers a b = true := by decide
private theorem cover (a b : V) (h : K.G.Adj a b) :
    ∃ i,endpoint i=(a,b) ∨ endpoint i=(b,a) := by
  refine ⟨lookup a b,?_⟩
  have H := cover_check a b
  change K.bit a b=true at h
  simpa [covers,h] using H
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i → zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit K :=
  attachedOfInteger K coords endpoint cover distinct unique nondeg sep inj (by decide)
    (by decide) (by decide)
#print axioms drawn
end sub14

namespace sub15
abbrev K := Prisms.p15
abbrev V := Fin 37
private def coords : V → ℤ×ℤ := ![(-1743, 480),(1749, 482),(4990, 1683),(7641, 3903),(9386, 6931),(9995, 10335),(9398, 13777),(7662, 16773),(5005, 19004),(1738, 20190),(-1743, 20198),(-5000, 19002),(-7661, 16788),(-9391, 13762),(-9984, 10357),(-9391, 6939),(-7675, 3929),(-4984, 1691),(-860, 5440),(868, 5432),(2505, 6002),(3841, 7115),(4690, 8626),(5014, 10339),(4717, 12039),(3828, 13575),(2511, 14667),(854, 15259),(-863, 15255),(-2516, 14687),(-3815, 13560),(-4693, 12070),(-5006, 10339),(-4684, 8650),(-3828, 7119),(-2505, 6017),(0, 0)]
private def endpoint : Fin 55 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 10),(10, 11),(11, 12),(12, 13),(13, 14),(14, 15),(15, 16),(16, 17),(17, 0),(18, 19),(19, 20),(20, 21),(21, 22),(22, 23),(23, 24),(24, 25),(25, 26),(26, 27),(27, 28),(28, 29),(29, 30),(30, 31),(31, 32),(32, 33),(33, 34),(34, 35),(35, 18),(0, 18),(1, 19),(2, 20),(3, 21),(4, 22),(5, 23),(6, 24),(7, 25),(8, 26),(9, 27),(10, 28),(11, 29),(12, 30),(13, 31),(14, 32),(15, 33),(16, 34),(17, 35),(0, 36),(1, 36)]
private def lookup (a b : V) : Fin 55 :=
  ((List.finRange 55).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
private def covers (a b : V) : Bool :=
  !(K.bit a b) || (endpoint (lookup a b) == (a,b)) || (endpoint (lookup a b) == (b,a))
private theorem cover_check : ∀ a b : V, covers a b = true := by decide
private theorem cover (a b : V) (h : K.G.Adj a b) :
    ∃ i,endpoint i=(a,b) ∨ endpoint i=(b,a) := by
  refine ⟨lookup a b,?_⟩
  have H := cover_check a b
  change K.bit a b=true at h
  simpa [covers,h] using H
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i → zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit K :=
  attachedOfInteger K coords endpoint cover distinct unique nondeg sep inj (by decide)
    (by decide) (by decide)
#print axioms drawn
end sub15
end DrawnPrisms
end CubicAttachment
