import SeventeenBridgeWitness0
import CubicLocalCut

/-! A connected cubic planar ambient graph attaining the seventeen-vertex
bridge-bearing cut type in a one-exit induced piece. -/
namespace CubicAttachment.SeventeenBridge.W0
open Finset SimpleGraph PlanarCertificates PlaneDiagram CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev W := Fin 26
private def ambMasks : W→ℕ := ![280,292,74,133,161,82,164,88,16387,7168,25088,82432,98816,99328,3328,33566720,14336,36700160,38273024,9699328,17432576,21102592,10747904,21495808,11534336,425984]
private def ambParent : W→W := ![0,8,3,0,0,4,2,3,0,10,14,14,9,10,8,13,11,25,25,18,17,17,18,19,20,15]
private def ambLevel : W→ℕ := ![0,2,2,1,1,2,3,2,1,4,3,3,5,4,2,5,4,7,7,8,8,8,8,9,9,6]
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

private def ambCoords : W→ℤ×ℤ := ![(0, 0),(-512, 5119),(-385, 5505),(-256, 5505),(1, 6145),(-767, 5376),(-639, 5375),(-129, 5761),(-639, 4991),(-2817, 2816),(-768, 767),(-1023, 4608),(-1407, 4096),(-1281, 1408),(-897, 4736),(-1536, 3969),(-1152, 4353),(-1665, 1793),(-1920, 3584),(-2689, 2816),(-2433, 2561),(-2176, 3073),(-2048, 3200),(-2433, 2943),(-2305, 2817),(-1791, 3711)]
private def ambEnds : Fin 39→W×W := ![(0, 3),(0, 4),(0, 8),(1, 2),(1, 5),(1, 8),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7),(8, 14),(9, 10),(9, 11),(9, 12),(10, 13),(10, 14),(11, 14),(11, 16),(12, 15),(12, 16),(13, 15),(13, 16),(15, 25),(17, 20),(17, 21),(17, 25),(18, 19),(18, 22),(18, 25),(19, 20),(19, 23),(20, 24),(21, 22),(21, 24),(22, 23),(23, 24)]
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
      s(piece_iso (8:V),piece_iso (14:V)) := by
  apply SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  let q := p.map piece_iso.symm.toHom
  let q' : G.Walk 8 14 := q.copy (by simp) (by simp)
  have E := SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp internal_bridge q'
  change s((8:V),(14:V)) ∈ (q.copy _ _).edges at E
  rw [SimpleGraph.Walk.edges_copy] at E
  change s((8:V),(14:V)) ∈ (p.map piece_iso.symm.toHom).edges at E
  rw [SimpleGraph.Walk.edges_map] at E
  obtain ⟨e,he,eq⟩ := List.mem_map.mp E
  have K : Sym2.map piece_iso.symm.toHom e =
      Sym2.map piece_iso.symm.toHom s(piece_iso (8:V),piece_iso (14:V)) := by
    simpa using eq
  have eq' := (Sym2.map.injective piece_iso.symm.injective) K
  exact eq' ▸ he

theorem piece_internal_bridge_adj :
    (ambient.induce (piece : Set W)).Adj (piece_iso (8:V)) (piece_iso (14:V)) :=
  piece_iso.map_rel_iff.mpr internal_bridge_adj

#print axioms piece_internal_bridge
#print axioms ambient_planar
#print axioms ambient_connected
#print axioms piece_single_exit
#print axioms piece_iso
end CubicAttachment.SeventeenBridge.W0
