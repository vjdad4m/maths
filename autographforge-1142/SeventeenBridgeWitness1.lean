import AttachmentDrawing
import PlanarTheorem

/-! Explicit planar seventeen-vertex bridge-bearing one-exit piece 2. -/
namespace CubicAttachment.SeventeenBridge.W1
open Finset SimpleGraph PlanarCertificates PlaneDiagram
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 17
private def masks : V→ℕ := ![280,292,74,133,161,82,164,88,8195,7168,49664,82432,98816,49408,11264,13312,6144]
private def parent : V→V := ![8,8,1,0,0,1,2,3,13,11,9,16,16,14,11,12,16]
private def level : V→ℕ := ![5,5,6,6,6,6,7,7,4,2,3,1,1,3,2,2,0]
def bit (a b : V) : Bool := (masks a).testBit b.val

def kit : Kit where
  size := 17
  port := 16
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

private def coords : V→ℤ×ℤ := ![(16224, 10926),(7575, 3100),(16375, 3875),(16325, 6225),(12825, 4974),(11650, 4949),(14600, 4425),(14576, 5599),(16974, 3301),(1749, 624),(5250, 1875),(17250, 18001),(7049, 151),(17599, 1551),(17300, 15651),(7024, 1324),(0, 0)]
private def endpoint : Fin 25→V×V := ![(0, 3),(0, 4),(0, 8),(1, 2),(1, 5),(1, 8),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7),(8, 13),(9, 10),(9, 11),(9, 12),(10, 14),(10, 15),(11, 14),(11, 16),(12, 15),(12, 16),(13, 14),(13, 15)]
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

private def shore (a : V) : Bool := decide (a.val<9)
private theorem ordinary_edge_stays : ∀ a b : V,
    G.Adj a b→s(a,b)≠s((8:V),(13:V))→shore a=shore b := by decide
theorem internal_bridge_adj : G.Adj (8:V) (13:V) := by decide
theorem internal_bridge : G.IsBridge s((8:V),(13:V)) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have stay {a b : V} (p : (G.deleteEdges {s((8:V),(13:V))}).Walk a b) :
      shore a=shore b := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      have e := SimpleGraph.deleteEdges_adj.mp h
      exact (ordinary_edge_stays _ _ e.1 (by simpa using e.2)).trans ih
  exact (by decide : shore (8:V)≠shore (13:V)) (stay w)

#print axioms model_planar
#print axioms internal_bridge
end CubicAttachment.SeventeenBridge.W1
