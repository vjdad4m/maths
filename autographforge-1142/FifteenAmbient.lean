import FifteenBridgeWitness
import CubicLocalCut

/-! A connected cubic planar ambient graph attaining the fifteen-vertex
lower bound for an internal bridge in a one-exit induced piece. -/
namespace CubicAttachment.FifteenBridge
open Finset SimpleGraph PlanarCertificates PlaneDiagram CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev W := Fin 24
private def ambMasks : W→ℕ := ![8388656,56,56,16390,7,7,17920,18688,4736,8512,10304,5248,10496,5632,200,9175040,9568256,2424832,4358144,5275648,2686976,5373952,2883584,98305]
private def ambParent : W→W := ![0,4,4,1,0,0,14,14,7,6,6,7,8,9,3,23,23,16,15,15,16,17,18,0]
private def ambLevel : W→ℕ := ![0,2,2,3,1,1,5,5,6,6,6,6,7,7,4,2,2,3,3,3,3,4,4,1]
def ambBit (a b : W) : Bool := (ambMasks a).testBit b.val

def ambient : SimpleGraph W where
  Adj a b := ambBit a b=true
  symm := ⟨by have e : ∀ a b,ambBit a b=ambBit b a := by decide
              intro a b h; exact e a b ▸ h⟩
  loopless := ⟨by have e : ∀ a,ambBit a a=false := by decide
                  intro a h; rw [e a] at h; contradiction⟩
instance : DecidableRel ambient.Adj := fun a b => inferInstanceAs (Decidable (ambBit a b=true))

theorem ambient_cubic : ∀ w, ambient.degree w=3 := by decide
theorem ambient_tri : ∀ a b c,ambient.Adj a b → ambient.Adj a c → ¬ambient.Adj b c := by decide
private theorem parent_ok : ∀ a : W,a≠0→ambient.Adj a (ambParent a) ∧ ambLevel (ambParent a)<ambLevel a := by decide
private theorem reach_zero (a : W) : ambient.Reachable a 0 := by
  induction n : ambLevel a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases q : a=0
    · subst a; exact SimpleGraph.Reachable.rfl
    · obtain ⟨ad,lt⟩ := parent_ok a q
      exact ad.reachable.trans (ih _ (n ▸ lt) _ rfl)
theorem ambient_connected : ambient.Connected := by
  constructor
  intro a b
  exact (reach_zero a).trans (reach_zero b).symm

private def ambCoords : W→ℤ×ℤ := ![(-1, 0),(3969, 1665),(5375, 129),(4993, 513),(2559, 255),(5632, 0),(2815, 384),(4736, 768),(3967, 1535),(3712, 1280),(4225, 1024),(4353, 897),(4095, 1280),(3968, 1151),(4864, 639),(511, 513),(2175, 640),(1407, 1409),(1153, 1153),(1663, 896),(1791, 768),(1537, 1152),(1408, 1023),(2433, 384)]
private def ambEnds : Fin 36→W×W := ![(0, 4),(0, 5),(0, 23),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 14),(6, 9),(6, 10),(6, 14),(7, 8),(7, 11),(7, 14),(8, 9),(8, 12),(9, 13),(10, 11),(10, 13),(11, 12),(12, 13),(15, 18),(15, 19),(15, 23),(16, 17),(16, 20),(16, 23),(17, 18),(17, 21),(18, 22),(19, 20),(19, 22),(20, 21),(21, 22)]
private def findEnd (a b : W) : Fin 36 :=
  ((List.finRange 36).find? fun i=>ambEnds i==(a,b) || ambEnds i==(b,a)).getD 0
private theorem endsOK : ∀ a b : W,ambBit a b=true →
    ambEnds (findEnd a b)=(a,b) ∨ ambEnds (findEnd a b)=(b,a) := by decide
private theorem coversAmb (a b : W) (ab : ambient.Adj a b) :
    ∃ e,ambEnds e=(a,b)∨ambEnds e=(b,a) := ⟨findEnd a b,endsOK a b ab⟩
private theorem ambDistinct : ∀ i,(ambEnds i).1≠(ambEnds i).2 := by decide
private theorem ambUnique : Function.Injective (ends ambEnds) := by decide
private theorem ambNondeg : ∀ i a,a∉ends ambEnds i → zDet ambCoords (ambEnds i).1 (ambEnds i).2 a≠0 := by decide
private theorem ambSep : ∀ i j,Disjoint (ends ambEnds i) (ends ambEnds j) →
    ZSide ambCoords ambEnds i j ∨ ZSide ambCoords ambEnds j i := by decide
private theorem ambInj : Function.Injective ambCoords := by decide

theorem ambient_planar : PlanarTheorem.HasIndependentEdgeDrawing ambient :=
  ⟨pos ambCoords,drawingOfInteger ambient ambCoords ambEnds coversAmb ambDistinct ambUnique ambNondeg ambSep ambInj⟩

def piece : Finset W := univ.filter (fun v=>v.val<15)
theorem piece_size : piece.card=15 := by decide
theorem piece_single_exit : crossing ambient piece=1 := by decide

private def inside (a : V) : (piece : Set W) := ⟨⟨a.val,by omega⟩,by simp [piece,a.isLt]⟩

private def insideEquiv : V ≃ (piece : Set W) where
  toFun := inside
  invFun x := ⟨x.val.val,by simpa [piece] using x.property⟩
  left_inv a := Fin.ext rfl
  right_inv a := Subtype.ext (Fin.ext rfl)

private theorem same_internal_edges : ∀ a b : V,
    ambient.Adj (inside a).val (inside b).val ↔ G.Adj a b := by decide

def piece_iso : G ≃g ambient.induce (piece : Set W) where
  toEquiv := insideEquiv
  map_rel_iff' := same_internal_edges _ _

theorem piece_internal_bridge :
    (ambient.induce (piece : Set W)).IsBridge
      s(piece_iso (3:V),piece_iso (14:V)) := by
  apply SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  let q := p.map piece_iso.symm.toHom
  let q' : G.Walk 3 14 := q.copy (by simp) (by simp)
  have E := SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp internal_bridge q'
  change s((3:V),(14:V)) ∈ (q.copy _ _).edges at E
  rw [SimpleGraph.Walk.edges_copy] at E
  change s((3:V),(14:V)) ∈ (p.map piece_iso.symm.toHom).edges at E
  rw [SimpleGraph.Walk.edges_map] at E
  obtain ⟨e,he,eq⟩ := List.mem_map.mp E
  have K : Sym2.map piece_iso.symm.toHom e =
      Sym2.map piece_iso.symm.toHom s(piece_iso (3:V),piece_iso (14:V)) := by
    simpa using eq
  have eq' := (Sym2.map.injective piece_iso.symm.injective) K
  exact eq' ▸ he

theorem piece_internal_bridge_adj :
    (ambient.induce (piece : Set W)).Adj (piece_iso (3:V)) (piece_iso (14:V)) :=
  piece_iso.map_rel_iff.mpr internal_bridge_adj

#print axioms piece_internal_bridge
#print axioms ambient_planar
#print axioms ambient_connected
#print axioms piece_single_exit
#print axioms piece_iso
end CubicAttachment.FifteenBridge
