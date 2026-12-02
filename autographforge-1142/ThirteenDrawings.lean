import ThirteenModels
import PlanarTheorem

namespace CubicAttachment.ThirteenPort
open Finset SimpleGraph PlanarCertificates PlaneDiagram
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

namespace D0
private def coords : V→ℤ×ℤ := ![(3285,10812),(-17002,15999),(-969,12227),(5604,13534),(-5128,13296),(293,14892),(2200,13992),(-23,13113),(2345,13468),(-1987,13615),(-347,14154),(5122,14441),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,4),(1,5),(1,12),(2,4),(2,7),(3,8),(3,11),(4,9),(5,10),(5,11),(6,8),(6,10),(6,11),(7,8),(7,9),(9,10)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 0 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 0).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 0) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D0

namespace D1
private def coords : V→ℤ×ℤ := ![(3467,10742),(-17002,15999),(-311,12213),(5322,13397),(-4776,13377),(82,14943),(454,13663),(1386,14094),(1616,13105),(-1827,13842),(-669,14296),(4639,14435),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,4),(1,5),(1,12),(2,4),(2,8),(3,8),(3,11),(4,9),(5,10),(5,11),(6,7),(6,8),(6,9),(7,10),(7,11),(9,10)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 1 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 1).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 1) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D1

namespace D2
private def coords : V→ℤ×ℤ := ![(1903,10775),(-17002,15999),(-2816,12093),(2739,13519),(-6427,13097),(-875,14518),(-2072,13163),(-3182,13474),(-2808,12858),(-724,13392),(-4198,13240),(-2114,13774),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,4),(1,5),(1,12),(2,4),(2,8),(3,5),(3,9),(4,10),(5,11),(6,7),(6,8),(6,9),(7,10),(7,11),(8,10),(9,11)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 2 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 2).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 2) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D2

namespace D3
private def coords : V→ℤ×ℤ := ![(2157,10722),(-17002,15999),(2823,13404),(-2291,12084),(-1143,14502),(-6260,13177),(-1821,13391),(-2550,13205),(-489,13142),(-1705,12828),(-2779,13770),(-3995,13456),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,4),(1,5),(1,12),(2,4),(2,8),(3,5),(3,9),(4,10),(5,11),(6,7),(6,8),(6,10),(7,9),(7,11),(8,9),(10,11)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 3 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 3).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 3) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D3

namespace D4
private def coords : V→ℤ×ℤ := ![(2764,10562),(-17002,15999),(2989,13025),(-632,11613),(-1638,14303),(-6828,13318),(-1836,12437),(-3086,12785),(-2417,11959),(-132,12355),(-3945,12376),(-4126,13451),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,4),(1,5),(1,12),(2,4),(2,9),(3,8),(3,9),(4,11),(5,10),(5,11),(6,7),(6,8),(6,9),(7,10),(7,11),(8,10)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 4 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 4).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 4) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D4

namespace D5
private def coords : V→ℤ×ℤ := ![(4107,10710),(-17002,15999),(6104,13209),(1123,12017),(-526,14751),(-5516,13555),(2172,13414),(-470,13359),(2974,12852),(4920,14116),(-1617,12664),(-2445,13916),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,4),(1,5),(1,12),(2,8),(2,9),(3,8),(3,10),(4,9),(4,11),(5,10),(5,11),(6,7),(6,8),(6,9),(7,10),(7,11)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 5 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 5).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 5) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D5

namespace D6
private def coords : V→ℤ×ℤ := ![(86,10574),(-17002,15999),(-2988,13521),(-3987,11323),(-8196,12874),(-5780,12764),(-5088,11716),(-5484,11923),(-5173,11454),(-4626,11768),(-6032,11805),(-5141,12104),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,2),(1,4),(1,12),(2,5),(3,8),(3,9),(4,5),(4,10),(5,11),(6,7),(6,8),(6,9),(7,10),(7,11),(8,10),(9,11)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 6 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 6).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 6) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D6

namespace D7
private def coords : V→ℤ×ℤ := ![(1373,10952),(-17002,15999),(-5019,12949),(2532,13714),(-889,14657),(-3056,13543),(-1505,13830),(-2030,13748),(-652,13642),(-2178,14061),(-1796,13558),(-2832,13844),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,2),(1,4),(1,12),(2,5),(3,4),(3,8),(4,9),(5,10),(5,11),(6,7),(6,8),(6,9),(7,10),(7,11),(8,10),(9,11)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 7 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 7).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 7) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D7

namespace D8
private def coords : V→ℤ×ℤ := ![(2577,11035),(-17002,15999),(-3806,13097),(5568,13812),(521,14966),(-872,13833),(3044,14198),(1475,14147),(2917,13879),(5405,14591),(1230,13860),(-106,14309),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,2),(1,4),(1,12),(2,5),(3,8),(3,9),(4,9),(4,11),(5,10),(5,11),(6,7),(6,8),(6,9),(7,10),(7,11),(8,10)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 8 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 8).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 8) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D8

namespace D9
private def coords : V→ℤ×ℤ := ![(3202,11056),(-17002,15999),(-2935,13152),(6866,13891),(1567,15190),(999,13998),(5474,14473),(4614,14687),(8109,14739),(6882,15040),(4236,14039),(1875,14617),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,2),(1,4),(1,12),(2,5),(3,8),(3,10),(4,9),(4,11),(5,10),(5,11),(6,7),(6,8),(6,10),(7,9),(7,11),(8,9)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 9 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 9).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 9) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D9

namespace D10
private def coords : V→ℤ×ℤ := ![(-667,10932),(-17002,15999),(-7013,12807),(-3022,13854),(-6170,13260),(-5696,13254),(-6085,13469),(-5837,13376),(-5405,13461),(-6250,13428),(-5533,13297),(-5929,13349),(0,0)]
private def endpoint : Fin 19→V×V := ![(0,2),(0,3),(0,12),(1,2),(1,3),(1,12),(2,4),(3,8),(4,5),(4,9),(5,10),(5,11),(6,7),(6,8),(6,9),(7,10),(7,11),(8,10),(9,11)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 10 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 10).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit (kit 10) :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)
end D10

theorem model_drawn (m : Model) : Nonempty (DrawnKit (kit m)) := by
  fin_cases m
  · exact ⟨D0.drawn⟩
  · exact ⟨D1.drawn⟩
  · exact ⟨D2.drawn⟩
  · exact ⟨D3.drawn⟩
  · exact ⟨D4.drawn⟩
  · exact ⟨D5.drawn⟩
  · exact ⟨D6.drawn⟩
  · exact ⟨D7.drawn⟩
  · exact ⟨D8.drawn⟩
  · exact ⟨D9.drawn⟩
  · exact ⟨D10.drawn⟩

theorem model_planar (m : Model) : PlanarTheorem.HasIndependentEdgeDrawing (model m) := by
  rw [←kit_graph]
  obtain ⟨D⟩ := model_drawn m
  exact ⟨_,D.ok⟩

#print axioms model_planar
end CubicAttachment.ThirteenPort
