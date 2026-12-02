import UnrestrictedBridgeWitness
import CubicLocalCut

/-! A connected triangle-free cubic ambient graph attaining the unrestricted
thirteen-vertex lower bound for a one-exit piece with an internal bridge. -/
namespace CubicAttachment.UnrestrictedBridge
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev W := Fin 20
private def ambMasks : W→ℕ := ![524336,56,56,4102,7,7,7168,3584,3584,4480,448,448,584,917504,458752,458752,573440,57344,57344,73729]
private def ambParent : W→W := ![0,4,4,1,0,0,12,9,9,12,6,6,3,19,16,16,19,13,13,0]
private def ambLevel : W→ℕ := ![0,2,2,3,1,1,5,6,6,5,6,6,4,2,3,3,2,3,3,1]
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

def piece : Finset W := univ.filter (fun v=>v.val<13)
theorem piece_size : piece.card=13 := by decide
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
      s(piece_iso (3:V),piece_iso (12:V)) := by
  apply SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  let q := p.map piece_iso.symm.toHom
  let q' : G.Walk 3 12 := q.copy (by simp) (by simp)
  have E := SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp internal_bridge q'
  change s((3:V),(12:V)) ∈ (q.copy _ _).edges at E
  rw [SimpleGraph.Walk.edges_copy] at E
  change s((3:V),(12:V)) ∈ (p.map piece_iso.symm.toHom).edges at E
  rw [SimpleGraph.Walk.edges_map] at E
  obtain ⟨e,he,eq⟩ := List.mem_map.mp E
  have K : Sym2.map piece_iso.symm.toHom e =
      Sym2.map piece_iso.symm.toHom s(piece_iso (3:V),piece_iso (12:V)) := by
    simpa using eq
  have eq' := (Sym2.map.injective piece_iso.symm.injective) K
  exact eq' ▸ he

theorem piece_internal_bridge_adj :
    (ambient.induce (piece : Set W)).Adj (piece_iso (3:V)) (piece_iso (12:V)) :=
  piece_iso.map_rel_iff.mpr internal_bridge_adj

#print axioms piece_internal_bridge
#print axioms ambient_connected
#print axioms piece_single_exit
#print axioms piece_iso
end CubicAttachment.UnrestrictedBridge
