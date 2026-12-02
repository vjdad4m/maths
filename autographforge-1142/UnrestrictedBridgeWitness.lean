import AttachmentKit

/-! An unrestricted thirteen-vertex one-exit piece whose internal bridge
joins an edge-subdivided K₃,₃ to K₃,₃ with one edge removed. -/
namespace CubicAttachment.UnrestrictedBridge
open Finset SimpleGraph 
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 13
private def masks : V→ℕ := ![48,56,56,4102,7,7,7168,3584,3584,4480,448,448,584]
private def parent : V→V := ![0,4,4,1,0,0,12,9,9,12,6,6,3]
private def level : V→ℕ := ![0,2,2,3,1,1,5,6,6,5,6,6,4]
def bit (a b : V) : Bool := (masks a).testBit b.val

def kit : Kit where
  size := 13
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

private def shore (a : V) : Bool := decide (a.val<6)

private theorem ordinary_edge_stays : ∀ a b : V,
    G.Adj a b→s(a,b)≠s((3:V),(12:V))→shore a=shore b := by decide

theorem internal_bridge_adj : G.Adj (3:V) (12:V) := by decide

theorem internal_bridge : G.IsBridge s((3:V),(12:V)) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have stay {a b : V} (p : (G.deleteEdges {s((3:V),(12:V))}).Walk a b) :
      shore a=shore b := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      have e := SimpleGraph.deleteEdges_adj.mp h
      exact (ordinary_edge_stays _ _ e.1 (by simpa using e.2)).trans ih
  exact (by decide : shore (3:V)≠shore (12:V)) (stay w)

#print axioms internal_bridge
end CubicAttachment.UnrestrictedBridge
