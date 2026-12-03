import ThreeCellLinking
import BridgeCountWeight

/-! Lower bounds on the ambient order, not just the order of the chosen region. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut ThreeCell
open scoped Sym2
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem complement_same_exits (A : Finset V) :
    crossing G (univ\A)=crossing G A := by
  rw [crossing_nlinks G (univ\A),crossing_nlinks G A]
  have eq : (univ : Finset V)\(univ\A)=A := by
    ext x
    simp
  rw [eq,nlinks_symm G A (univ\A)]

theorem ambient_planar_extra_nine (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) :
    A.card+9≤Fintype.card V := by
  have o : crossing G (univ\A)=1 := (complement_same_exits G A).trans one
  have N := planar_min_vertices G cub tri plane (E:=∅) o (fun e m=>False.elim (notMem_empty e m))
  simp at N
  have sum := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at sum
  omega

theorem ambient_unrestricted_extra_seven (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (one : crossing G A=1) :
    A.card+7≤Fintype.card V := by
  have o : crossing G (univ\A)=1 := (complement_same_exits G A).trans one
  have N := unrestricted_min_vertices G cub tri (E:=∅) o (fun e m=>False.elim (notMem_empty e m))
  simp at N
  have sum := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at sum
  omega

theorem ambient_planar_minimum (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) : 18+5*E.card+E.card%2≤Fintype.card V := by
  have a := ambient_planar_extra_nine G cub tri plane one
  have b := planar_min_vertices G cub tri plane one marks
  omega

theorem ambient_unrestricted_minimum (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) : 14+4*E.card+2*(E.card%2)≤Fintype.card V := by
  have a := ambient_unrestricted_extra_seven G cub tri one
  have b := unrestricted_min_vertices G cub tri one marks
  omega

#print axioms ambient_planar_minimum
#print axioms ambient_unrestricted_minimum
end CubicAttachment.BridgeWeight
