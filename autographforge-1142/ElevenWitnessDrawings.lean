import ElevenWitnessModels
import PlanarTheorem

namespace CubicAttachment.ElevenWitnessPort
open Finset SimpleGraph PlanarCertificates PlaneDiagram
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

namespace D0
private def coords : V→ℤ×ℤ := ![(61,10650),(-17002,15999),(-2805,13547),(-4340,11621),(-8470,12919),(-5326,12836),(-6173,12007),(-5054,12281),(-6752,12812),(-6001,12381),(0,0)]
private def endpoint : Fin 16→V×V := ![(0,2),(0,3),(0,10),(1,2),(1,4),(1,10),(2,5),(3,6),(3,7),(4,6),(4,8),(5,7),(5,8),(6,9),(7,9),(8,9)]
private def lookup (a b : V) : Fin 16 :=
  ((List.finRange 16).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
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
private def coords : V→ℤ×ℤ := ![(2069,10738),(-17002,15999),(2808,13453),(-2509,12084),(-1004,14509),(-6323,13135),(-758,13263),(-2206,12892),(-2395,13717),(-3843,13343),(0,0)]
private def endpoint : Fin 16→V×V := ![(0,2),(0,3),(0,10),(1,4),(1,5),(1,10),(2,4),(2,6),(3,5),(3,7),(4,8),(5,9),(6,7),(6,8),(7,9),(8,9)]
private def lookup (a b : V) : Fin 16 :=
  ((List.finRange 16).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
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
private def coords : V→ℤ×ℤ := ![(3686,10754),(-17002,15999),(40,12258),(5739,13376),(-4678,13460),(2284,13135),(-165,14873),(4873,14331),(-1342,14057),(1725,13799),(0,0)]
private def endpoint : Fin 16→V×V := ![(0,2),(0,3),(0,10),(1,4),(1,6),(1,10),(2,4),(2,5),(3,5),(3,7),(4,8),(5,9),(6,7),(6,8),(7,9),(8,9)]
private def lookup (a b : V) : Fin 16 :=
  ((List.finRange 16).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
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

theorem model_drawn (m : Model) : Nonempty (DrawnKit (kit m)) := by
  fin_cases m
  · exact ⟨D0.drawn⟩
  · exact ⟨D1.drawn⟩
  · exact ⟨D2.drawn⟩

theorem model_planar (m : Model) : PlanarTheorem.HasIndependentEdgeDrawing (model m) := by
  rw [←kit_graph]
  obtain ⟨D⟩ := model_drawn m
  exact ⟨_,D.ok⟩

#print axioms model_planar
end CubicAttachment.ElevenWitnessPort
