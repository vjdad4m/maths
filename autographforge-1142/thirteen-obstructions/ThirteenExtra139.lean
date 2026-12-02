import K33SubdivisionParity

/-! Explicit Kuratowski certificates for a finite candidate list.
This does not assert that the list exhausts all nonplanar candidates. -/
namespace CubicAttachment.ThirteenPort.Exclusions.N139
open Finset SimpleGraph ParitySegments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 13
abbrev Model := Fin 8

def masks (m : Model) : V→ℕ := ![![4108,4144,385,641,770,3074,3200,76,1044,2072,352,608,3],![4108,4144,385,641,770,3074,3328,1036,84,2072,224,608,3],![4108,4144,385,769,2562,3074,1408,2116,76,1048,608,176,3],![4108,4144,385,769,2562,3074,2432,1092,76,1048,672,112,3],![4108,4144,385,769,2562,3074,1664,2116,1036,88,352,176,3],![4108,4144,385,769,2562,3074,2688,1092,1036,88,416,112,3],![4108,4144,385,2305,2562,3074,896,1092,76,1104,672,56,3],![4108,4144,385,2305,2562,3074,1792,1540,76,208,224,56,3]] m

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

private def A0 : Fin 3→V := ![3,10,11]
private def B0 : Fin 3→V := ![5,6,9]
private def routes0 : Fin 3→Fin 3→List V := ![![[3, 0, 12, 1, 5],[3, 7, 6],[3, 9]],![[10, 5],[10, 6],[10, 8, 4, 9]],![[11, 5],[11, 6],[11, 9]]]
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
private def B1 : Fin 3→V := ![5,6,9]
private def routes1 : Fin 3→Fin 3→List V := ![![[4, 1, 5],[4, 8, 6],[4, 9]],![[10, 5],[10, 6],[10, 7, 3, 9]],![[11, 5],[11, 6],[11, 9]]]
private def obstruction1 : K33Subdivision (model 1) where
  left := A1
  right := B1
  right_inj := by decide
  link := routes1
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A2 : Fin 3→V := ![3,10,11]
private def B2 : Fin 3→V := ![5,6,9]
private def routes2 : Fin 3→Fin 3→List V := ![![[3, 0, 12, 1, 5],[3, 8, 6],[3, 9]],![[10, 5],[10, 6],[10, 9]],![[11, 5],[11, 7, 6],[11, 4, 9]]]
private def obstruction2 : K33Subdivision (model 2) where
  left := A2
  right := B2
  right_inj := by decide
  link := routes2
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A3 : Fin 3→V := ![3,10,11]
private def B3 : Fin 3→V := ![5,6,9]
private def routes3 : Fin 3→Fin 3→List V := ![![[3, 0, 12, 1, 5],[3, 8, 6],[3, 9]],![[10, 5],[10, 7, 6],[10, 9]],![[11, 5],[11, 6],[11, 4, 9]]]
private def obstruction3 : K33Subdivision (model 3) where
  left := A3
  right := B3
  right_inj := by decide
  link := routes3
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A4 : Fin 3→V := ![7,9,10]
private def B4 : Fin 3→V := ![6,8,11]
private def routes4 : Fin 3→Fin 3→List V := ![![[7, 6],[7, 2, 8],[7, 11]],![[9, 6],[9, 3, 8],[9, 4, 11]],![[10, 6],[10, 8],[10, 5, 11]]]
private def obstruction4 : K33Subdivision (model 4) where
  left := A4
  right := B4
  right_inj := by decide
  link := routes4
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A5 : Fin 3→V := ![2,6,10]
private def B5 : Fin 3→V := ![5,7,8]
private def routes5 : Fin 3→Fin 3→List V := ![![[2, 0, 12, 1, 5],[2, 7],[2, 8]],![[6, 11, 5],[6, 7],[6, 9, 3, 8]],![[10, 5],[10, 7],[10, 8]]]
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
private def B6 : Fin 3→V := ![1,9,11]
private def routes6 : Fin 3→Fin 3→List V := ![![[3, 0, 12, 1],[3, 8, 6, 9],[3, 11]],![[4, 1],[4, 9],[4, 11]],![[5, 1],[5, 10, 9],[5, 11]]]
private def obstruction6 : K33Subdivision (model 6) where
  left := A6
  right := B6
  right_inj := by decide
  link := routes6
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A7 : Fin 3→V := ![6,7,11]
private def B7 : Fin 3→V := ![8,9,10]
private def routes7 : Fin 3→Fin 3→List V := ![![[6, 8],[6, 9],[6, 10]],![[7, 2, 8],[7, 9],[7, 10]],![[11, 3, 8],[11, 4, 9],[11, 5, 10]]]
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
end CubicAttachment.ThirteenPort.Exclusions.N139
