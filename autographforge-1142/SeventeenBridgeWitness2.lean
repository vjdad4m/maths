import AttachmentDrawing
import PlanarTheorem

/-! Explicit planar seventeen-vertex bridge-bearing one-exit piece 3. -/
namespace CubicAttachment.SeventeenBridge.W2
open Finset SimpleGraph PlanarCertificates PlaneDiagram
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 17
private def masks : V→ℕ := ![1036,1044,35,193,322,388,536,552,560,448,32771,28672,67584,100352,100352,25600,28672]
private def parent : V→V := ![10,10,0,0,1,2,3,3,4,6,15,12,12,11,11,13,12]
private def level : V→ℕ := ![5,5,6,6,6,7,7,7,7,8,4,1,0,2,2,3,1]
def bit (a b : V) : Bool := (masks a).testBit b.val

def kit : Kit where
  size := 17
  port := 12
  bit := bit
  bsymm := by decide
  bloop := by decide
  btri := by decide
  degreeOK := by decide
  parent := parent
  level := level
  parentOK := by decide

def G : SimpleGraph V := kit.G
instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (bit a b=true))

private def coords : V→ℤ×ℤ := ![(-2324, 1224),(-2050, 14151),(-11125, 2000),(-2899, 1826),(-2799, 6525),(-9949, 1975),(-2850, 4175),(-5251, 1874),(-6376, 4250),(-4624, 3626),(-12901, 1450),(375, 17626),(0, 0),(-1749, 624),(-17625, 376),(-14074, 1475),(-1176, 26)]
private def endpoint : Fin 25→V×V := ![(0, 2),(0, 3),(0, 10),(1, 2),(1, 4),(1, 10),(2, 5),(3, 6),(3, 7),(4, 6),(4, 8),(5, 7),(5, 8),(6, 9),(7, 9),(8, 9),(10, 15),(11, 12),(11, 13),(11, 14),(12, 16),(13, 15),(13, 16),(14, 15),(14, 16)]
private def lookup (a b : V) : Fin 25 :=
  ((List.finRange 25).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit a b=true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : kit.G.Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
noncomputable def drawn : DrawnKit kit :=
  attachedOfInteger _ coords endpoint covers distinct unique nondeg sep inj
    (by decide) (by decide) (by decide)

theorem model_planar : PlanarTheorem.HasIndependentEdgeDrawing G := ⟨_,drawn.ok⟩

private def shore (a : V) : Bool := decide (a.val<11)
private theorem ordinary_edge_stays : ∀ a b : V,
    G.Adj a b→s(a,b)≠s((10:V),(15:V))→shore a=shore b := by decide
theorem internal_bridge_adj : G.Adj (10:V) (15:V) := by decide
theorem internal_bridge : G.IsBridge s((10:V),(15:V)) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have stay {a b : V} (p : (G.deleteEdges {s((10:V),(15:V))}).Walk a b) :
      shore a=shore b := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      have e := SimpleGraph.deleteEdges_adj.mp h
      exact (ordinary_edge_stays _ _ e.1 (by simpa using e.2)).trans ih
  exact (by decide : shore (10:V)≠shore (15:V)) (stay w)

#print axioms model_planar
#print axioms internal_bridge
end CubicAttachment.SeventeenBridge.W2
