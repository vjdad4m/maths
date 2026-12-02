import AttachmentDrawing
import GraftForts
import Mathlib.Data.Fin.VecNotation

/-! A planar triangle-free one-port cubic kit with a nonport twin pair.
The shell is K₂,₃; the two nonport vertices on its three-vertex side
each attach by a bridge to a copy of the subdivided cube. -/
namespace CubicAttachment.PlanarTwinKit
open Finset PlanarCertificates PlaneDiagram
set_option maxHeartbeats 60000000
set_option maxRecDepth 32000

abbrev V := Fin 23
private def masks : V→ℕ := ![28,28,3,8195,4194307,8960,9344,2368,4256,5152,2624,5248,2816,104,4587520,4784128,1212416,2179072,2637824,1343488,2686976,1441792,49168]
private def par : V→V := ![2,2,2,0,0,13,13,6,5,5,6,7,8,3,22,22,15,14,14,15,16,17,4]
private def lev : V→ℕ := ![1,1,0,2,2,4,4,5,5,5,5,6,6,3,4,4,5,5,5,5,6,6,3]
abbrev K : Kit where
  size := 23
  port := 2
  bit := fun a b => (masks a).testBit b.val
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := par
  level := lev
  parentOK := by decide

private theorem eqTwin : ∀u : V,K.bit u 0=K.bit u 1 := by decide
def twin : GraftForts.Twin K where
  a := 0
  b := 1
  ne := by decide
  noA := by decide
  noB := by decide
  same u := by change (K.bit u 0=true) ↔ (K.bit u 1=true); rw [eqTwin]

theorem bound : ∀u : V,K.level u≤6 := by decide

private def coords : V → ℤ×ℤ := ![(-16026, 10029),(15983, 9979),(0, 0),(-11, 10014),(27, 29985),(-707, 12023),(722, 12022),(682, 13455),(-704, 13456),(-330, 12376),(355, 12419),(382, 13137),(-353, 13105),(8, 11970),(-704, 32070),(726, 32028),(709, 33435),(-705, 33481),(-334, 32426),(334, 32428),(340, 33140),(-371, 33110),(-25, 31991)]
private def endpoint : Fin 34 → V×V := ![(0, 2),(0, 3),(0, 4),(1, 2),(1, 3),(1, 4),(6, 7),(7, 8),(8, 5),(9, 10),(10, 11),(11, 12),(12, 9),(5, 9),(6, 10),(7, 11),(8, 12),(5, 13),(6, 13),(3, 13),(15, 16),(16, 17),(17, 14),(18, 19),(19, 20),(20, 21),(21, 18),(14, 18),(15, 19),(16, 20),(17, 21),(14, 22),(15, 22),(4, 22)]
private def lookup (a b : V) : Fin 34 :=
  ((List.finRange 34).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
private def covers (a b : V) : Bool :=
  !(K.bit a b) || (endpoint (lookup a b) == (a,b)) || (endpoint (lookup a b) == (b,a))
private theorem cover_check : ∀ a b : V, covers a b = true := by decide
private theorem cover (a b : V) (h : K.G.Adj a b) :
    ∃ i,endpoint i=(a,b) ∨ endpoint i=(b,a) := by
  refine ⟨lookup a b,?_⟩
  have H := cover_check a b
  change (masks a).testBit b.val=true at h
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
#print axioms twin
end CubicAttachment.PlanarTwinKit
