import K33SubdivisionParity

/-! Explicit Kuratowski certificates for a finite candidate list.
This does not assert that the list exhausts all nonplanar candidates. -/
namespace CubicAttachment.ThirteenPort.Exclusions.N115
open Finset SimpleGraph ParitySegments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 13
abbrev Model := Fin 8

def masks (m : Model) : V→ℕ := ![![4108,4144,193,193,770,3074,268,1036,2128,3088,672,800,3],![4108,4144,193,641,770,3074,1284,1036,2128,2072,224,800,3],![4108,4144,193,641,770,3074,1284,2060,2128,1048,608,416,3],![4108,4144,193,641,770,3074,1540,2060,3088,88,352,416,3],![4108,4144,193,641,770,3074,3076,268,1168,2072,352,608,3],![4108,4144,193,769,770,3074,1284,3076,88,2072,224,672,3],![4108,4144,193,2305,2562,3074,772,1284,200,1104,672,56,3],![4108,4144,193,2305,2562,3074,772,1540,1096,208,416,56,3]] m

def raw (m : Model) (a b : V) : Bool := (masks m a).testBit b.val
def bit (m : Model) (a b : V) : Bool := (raw m a b && raw m b a) && decide (a≠b)
def model (m : Model) : SimpleGraph V where
  Adj a b := bit m a b=true
  symm := ⟨by
    intro a b e
    simpa [bit,Bool.and_comm,ne_comm] using e⟩
  loopless := ⟨by intro a; simp [bit]⟩
instance (m : Model) : DecidableRel (model m).Adj :=
  fun a b=>inferInstanceAs (Decidable (bit m a b=true))

private def A0 : Fin 3→V := ![4,10,11]
private def B0 : Fin 3→V := ![5,8,9]
private def routes0 : Fin 3→Fin 3→List V := ![![[4, 1, 5],[4, 8],[4, 9]],![[10, 5],[10, 7, 3, 6, 8],[10, 9]],![[11, 5],[11, 8],[11, 9]]]
private def obstruction0 : K33Subdivision (model 0) where
  left := A0
  right := B0
  right_inj := by decide
  link := routes0
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A1 : Fin 3→V := ![4,10,11]
private def B1 : Fin 3→V := ![5,8,9]
private def routes1 : Fin 3→Fin 3→List V := ![![[4, 1, 5],[4, 8],[4, 9]],![[10, 5],[10, 6, 8],[10, 7, 3, 9]],![[11, 5],[11, 8],[11, 9]]]
private def obstruction1 : K33Subdivision (model 1) where
  left := A1
  right := B1
  right_inj := by decide
  link := routes1
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A2 : Fin 3→V := ![6,9,11]
private def B2 : Fin 3→V := ![7,8,10]
private def routes2 : Fin 3→Fin 3→List V := ![![[6, 2, 7],[6, 8],[6, 10]],![[9, 3, 7],[9, 4, 8],[9, 10]],![[11, 7],[11, 8],[11, 5, 10]]]
private def obstruction2 : K33Subdivision (model 2) where
  left := A2
  right := B2
  right_inj := by decide
  link := routes2
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A3 : Fin 3→V := ![4,10,11]
private def B3 : Fin 3→V := ![5,8,9]
private def routes3 : Fin 3→Fin 3→List V := ![![[4, 1, 5],[4, 8],[4, 9]],![[10, 5],[10, 8],[10, 6, 9]],![[11, 5],[11, 8],[11, 7, 3, 9]]]
private def obstruction3 : K33Subdivision (model 3) where
  left := A3
  right := B3
  right_inj := by decide
  link := routes3
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A4 : Fin 3→V := ![5,6,8]
private def B4 : Fin 3→V := ![7,10,11]
private def routes4 : Fin 3→Fin 3→List V := ![![[5, 1, 12, 0, 3, 7],[5, 10],[5, 11]],![[6, 2, 7],[6, 10],[6, 11]],![[8, 7],[8, 10],[8, 4, 9, 11]]]
private def obstruction4 : K33Subdivision (model 4) where
  left := A4
  right := B4
  right_inj := by decide
  link := routes4
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A5 : Fin 3→V := ![3,4,11]
private def B5 : Fin 3→V := ![1,8,9]
private def routes5 : Fin 3→Fin 3→List V := ![![[3, 0, 12, 1],[3, 8],[3, 9]],![[4, 1],[4, 8],[4, 9]],![[11, 5, 1],[11, 7, 10, 6, 8],[11, 9]]]
private def obstruction5 : K33Subdivision (model 5) where
  left := A5
  right := B5
  right_inj := by decide
  link := routes5
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A6 : Fin 3→V := ![3,4,5]
private def B6 : Fin 3→V := ![1,10,11]
private def routes6 : Fin 3→Fin 3→List V := ![![[3, 0, 12, 1],[3, 8, 7, 10],[3, 11]],![[4, 1],[4, 9, 10],[4, 11]],![[5, 1],[5, 10],[5, 11]]]
private def obstruction6 : K33Subdivision (model 6) where
  left := A6
  right := B6
  right_inj := by decide
  link := routes6
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A7 : Fin 3→V := ![3,4,5]
private def B7 : Fin 3→V := ![1,10,11]
private def routes7 : Fin 3→Fin 3→List V := ![![[3, 0, 12, 1],[3, 8, 10],[3, 11]],![[4, 1],[4, 9, 7, 10],[4, 11]],![[5, 1],[5, 10],[5, 11]]]
private def obstruction7 : K33Subdivision (model 7) where
  left := A7
  right := B7
  right_inj := by decide
  link := routes7
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded (m : Model) : ¬PlanarTheorem.HasIndependentEdgeDrawing (model m) := by
  intro P
  fin_cases m
  · exact obstruction0.no_drawing P
  · exact obstruction1.no_drawing P
  · exact obstruction2.no_drawing P
  · exact obstruction3.no_drawing P
  · exact obstruction4.no_drawing P
  · exact obstruction5.no_drawing P
  · exact obstruction6.no_drawing P
  · exact obstruction7.no_drawing P

#print axioms excluded
end CubicAttachment.ThirteenPort.Exclusions.N115
