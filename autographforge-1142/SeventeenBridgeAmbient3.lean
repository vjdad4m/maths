import SeventeenBridgeWitness3
import CubicLocalCut

/-! A connected cubic planar ambient graph attaining the seventeen-vertex
bridge-bearing cut type in a one-exit induced piece. -/
namespace CubicAttachment.SeventeenBridge.W3
open Finset SimpleGraph PlanarCertificates PlaneDiagram CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev W := Fin 26
private def ambMasks : W→ℕ := ![1036,1072,81,161,262,522,388,584,592,416,32771,28672,33622016,100352,100352,25600,28672,36700160,38273024,9699328,17432576,21102592,10747904,21495808,11534336,397312]
private def ambParent : W→W := ![0,10,0,0,2,3,2,3,4,5,0,13,11,15,15,10,13,25,25,18,17,17,18,19,20,12]
private def ambLevel : W→ℕ := ![0,2,1,1,2,2,2,2,3,3,1,4,5,3,3,2,4,7,7,8,8,8,8,9,9,6]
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

private def ambCoords : W→ℤ×ℤ := ![(0, 0),(-640, 4736),(-385, 5376),(0, 6145),(-513, 5249),(-1025, 5120),(-255, 5632),(-128, 5761),(-767, 5121),(-895, 5121),(-767, 4609),(-2687, 2687),(-1535, 3711),(-895, 897),(-1152, 4223),(-1023, 4352),(-1279, 3968),(-1407, 1536),(-1792, 3456),(-2560, 2689),(-2303, 2431),(-2047, 2944),(-1919, 3071),(-2304, 2817),(-2175, 2689),(-1663, 3585)]
private def ambEnds : Fin 39→W×W := ![(0, 2),(0, 3),(0, 10),(1, 4),(1, 5),(1, 10),(2, 4),(2, 6),(3, 5),(3, 7),(4, 8),(5, 9),(6, 7),(6, 8),(7, 9),(8, 9),(10, 15),(11, 12),(11, 13),(11, 14),(12, 16),(12, 25),(13, 15),(13, 16),(14, 15),(14, 16),(17, 20),(17, 21),(17, 25),(18, 19),(18, 22),(18, 25),(19, 20),(19, 23),(20, 24),(21, 22),(21, 24),(22, 23),(23, 24)]
private def findEnd (a b : W) : Fin 39 :=
  ((List.finRange 39).find? fun i=>ambEnds i==(a,b) || ambEnds i==(b,a)).getD 0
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

def piece : Finset W := univ.filter (fun v=>v.val<17)
theorem piece_size : piece.card=17 := by decide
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
      s(piece_iso (10:V),piece_iso (15:V)) := by
  apply SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  let q := p.map piece_iso.symm.toHom
  let q' : G.Walk 10 15 := q.copy (by simp) (by simp)
  have E := SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp internal_bridge q'
  change s((10:V),(15:V)) ∈ (q.copy _ _).edges at E
  rw [SimpleGraph.Walk.edges_copy] at E
  change s((10:V),(15:V)) ∈ (p.map piece_iso.symm.toHom).edges at E
  rw [SimpleGraph.Walk.edges_map] at E
  obtain ⟨e,he,eq⟩ := List.mem_map.mp E
  have K : Sym2.map piece_iso.symm.toHom e =
      Sym2.map piece_iso.symm.toHom s(piece_iso (10:V),piece_iso (15:V)) := by
    simpa using eq
  have eq' := (Sym2.map.injective piece_iso.symm.injective) K
  exact eq' ▸ he

theorem piece_internal_bridge_adj :
    (ambient.induce (piece : Set W)).Adj (piece_iso (10:V)) (piece_iso (15:V)) :=
  piece_iso.map_rel_iff.mpr internal_bridge_adj

#print axioms piece_internal_bridge
#print axioms ambient_planar
#print axioms ambient_connected
#print axioms piece_single_exit
#print axioms piece_iso
end CubicAttachment.SeventeenBridge.W3
