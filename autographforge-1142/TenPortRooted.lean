import TenPortComplete

/-! The planar ten-vertex bodies have eleven rooted types: nine swap both
ports, and the asymmetric body has two orientations. -/
namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0

abbrev RootedModel := Fin 11
def asym : PlanarModel := 8

def planarToRooted (k : PlanarModel) : RootedModel := ⟨k.val,by omega⟩
def rootedIndex (k : RootedModel) : Model :=
  if h : k.val<10 then planarIndex ⟨k.val,h⟩ else planarIndex asym
def rootedBridge (k : RootedModel) : V := if k=10 then 9 else 8
def rootedExterior (k : RootedModel) : V := if k=10 then 8 else 9

private def swapMap : PlanarModel→V→V := ![![1,0,3,2,6,7,4,5,9,8],![0,2,1,3,4,6,5,7,9,8],![2,3,0,1,6,7,4,5,9,8],![2,3,0,1,6,7,4,5,9,8],![2,3,0,1,4,7,6,5,9,8],![2,3,0,1,6,7,4,5,9,8],![2,3,0,1,6,7,4,5,9,8],![2,3,0,1,7,5,6,4,9,8],![0,1,2,3,4,5,6,7,8,9],![2,3,0,1,4,5,6,7,9,8]]
private theorem swap_inj (k : PlanarModel) : Function.Injective (swapMap k) := by
  fin_cases k <;> decide
private theorem swap_edges (k : PlanarModel) : ∀ a b : V,
    (rep (planarIndex k)).Adj (swapMap k a) (swapMap k b)↔(rep (planarIndex k)).Adj a b := by
  fin_cases k <;> decide
noncomputable def swap (k : PlanarModel) : rep (planarIndex k) ≃g rep (planarIndex k) where
  toEquiv := Equiv.ofBijective (swapMap k) ⟨swap_inj k,Finite.surjective_of_injective (swap_inj k)⟩
  map_rel_iff' := swap_edges k _ _
private theorem swap_8 (k : PlanarModel) : k≠asym → swap k 8=9 := by fin_cases k <;> decide
private theorem swap_9 (k : PlanarModel) : k≠asym → swap k 9=8 := by fin_cases k <;> decide
private theorem ports (k : PlanarModel) : ∀ a : V,
    (rep (planarIndex k)).degree a=2↔a=8∨a=9 := by fin_cases k <;> decide
private theorem root_index (k : PlanarModel) : rootedIndex (planarToRooted k)=planarIndex k := by
  unfold rootedIndex planarToRooted
  simp [k.isLt]
private theorem root_b (k : PlanarModel) : rootedBridge (planarToRooted k)=8 := by
  unfold rootedBridge planarToRooted
  have no : (⟨k.val,by omega⟩ : RootedModel)≠10 := by intro e; exact (Nat.ne_of_lt k.isLt) (congrArg (fun i : RootedModel=>i.val) e)
  rw [if_neg no]
private theorem root_p (k : PlanarModel) : rootedExterior (planarToRooted k)=9 := by
  unfold rootedExterior planarToRooted
  have no : (⟨k.val,by omega⟩ : RootedModel)≠10 := by intro e; exact (Nat.ne_of_lt k.isLt) (congrArg (fun i : RootedModel=>i.val) e)
  rw [if_neg no]

theorem classify_rooted {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (size : Fintype.card W=10)
    {p q : W} (diff : p≠q) (deg : ∀ a,H.degree a=if a=p∨a=q then 2 else 3)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing H) :
    ∃ k : RootedModel,∃ F : H ≃g rep (rootedIndex k),
      F p=rootedBridge k ∧ F q=rootedExterior k := by
  obtain ⟨k,⟨F⟩⟩ := classify_planar H size diff deg tri plane
  have p2 : H.degree p=2 := by rw [deg]; simp
  have q2 : H.degree q=2 := by rw [deg]; simp
  have a := (ports k (F p)).mp ((F.degree_eq p).trans p2)
  have b := (ports k (F q)).mp ((F.degree_eq q).trans q2)
  have sep : F p≠F q := fun e=>diff (F.injective e)
  let r := planarToRooted k
  have lift (J : H ≃g rep (planarIndex k)) (e : J p=8) (f : J q=9) :
      ∃ B : H ≃g rep (rootedIndex r), B p=rootedBridge r ∧ B q=rootedExterior r := by
    let J' : H ≃g rep (rootedIndex r) := {
      toEquiv := J.toEquiv
      map_rel_iff' := by intro u v; rw [root_index]; exact J.map_rel_iff }
    refine ⟨J',?_,?_⟩
    · change J p=rootedBridge r; rw [root_b]; exact e
    · change J q=rootedExterior r; rw [root_p]; exact f
  rcases a with a8|a9
  · have b9 := b.resolve_left (fun b8=>sep (a8.trans b8.symm))
    exact ⟨r,lift F a8 b9⟩
  · have b8 := b.resolve_right (fun b9=>sep (a9.trans b9.symm))
    by_cases h : k=asym
    · subst k
      exact ⟨10,F,a9,b8⟩
    · exact ⟨r,lift (F.trans (swap k))
        (by change swap k (F p)=8; rw [a9,swap_9 k h])
        (by change swap k (F q)=9; rw [b8,swap_8 k h])⟩

#print axioms classify_rooted
end CubicAttachment.TenTwoExit
