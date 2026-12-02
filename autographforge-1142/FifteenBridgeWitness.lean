import AttachmentDrawing
import PlanarTheorem

/-! A planar thirteen-port bridge-free census ends before this explicit
fifteen-vertex piece, which has an internal bridge. -/
namespace CubicAttachment.FifteenBridge
open Finset SimpleGraph PlanarCertificates PlaneDiagram
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 15
private def masks : V→ℕ := ![48,56,56,16390,7,7,17920,18688,4736,8512,10304,5248,10496,5632,200]
private def parent : V→V := ![0,4,4,1,0,0,14,14,7,6,6,7,8,9,3]
private def level : V→ℕ := ![0,2,2,3,1,1,5,5,6,6,6,6,7,7,4]
def bit (a b : V) : Bool := (masks a).testBit b.val

def kit : Kit where
  size := 15
  port := 0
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

private def coords : V→ℤ×ℤ := ![(0, 0),(-128, 512),(-1665, 1664),(-1407, 1793),(-1, 3329),(-257, 255),(-256, 2945),(-1153, 1793),(-895, 1663),(-384, 1281),(-639, 2048),(-895, 1919),(-768, 1793),(-513, 1408),(-1280, 1792)]
private def endpoint : Fin 22→V×V := ![(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 14),(6, 9),(6, 10),(6, 14),(7, 8),(7, 11),(7, 14),(8, 9),(8, 12),(9, 13),(10, 11),(10, 13),(11, 12),(12, 13)]
private def lookup (a b : V) : Fin 22 :=
  ((List.finRange 22).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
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

private def shore (a : V) : Bool := decide (a.val<6)

private theorem ordinary_edge_stays : ∀ a b : V,
    G.Adj a b→s(a,b)≠s((3:V),(14:V))→shore a=shore b := by decide

theorem internal_bridge_adj : G.Adj (3:V) (14:V) := by decide

theorem internal_bridge : G.IsBridge s((3:V),(14:V)) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have stay {a b : V} (p : (G.deleteEdges {s((3:V),(14:V))}).Walk a b) :
      shore a=shore b := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      have e := SimpleGraph.deleteEdges_adj.mp h
      exact (ordinary_edge_stays _ _ e.1 (by simpa using e.2)).trans ih
  exact (by decide : shore (3:V)≠shore (14:V)) (stay w)

#print axioms model_planar
#print axioms internal_bridge
end CubicAttachment.FifteenBridge
