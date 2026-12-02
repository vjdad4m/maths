import K33SubdivisionParity

/-! Explicit Kuratowski certificates for a finite candidate list.
This does not assert that the list exhausts all nonplanar candidates. -/
namespace CubicAttachment.ThirteenPort.Exclusions.B18
open Finset SimpleGraph ParitySegments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 13
abbrev Model := Fin 9

def masks (m : Model) : V→ℕ := ![![4108,4144,145,2305,518,3074,2432,580,1096,1168,800,104,3],![4108,4144,145,769,518,3074,1664,2116,3080,88,352,416,3],![4108,4144,145,2305,518,3074,2688,324,1160,1104,800,104,3],![4108,4144,145,2305,518,3074,2688,1092,1544,336,416,104,3],![4108,4144,145,769,518,3074,3200,324,1160,2072,352,608,3],![4108,4144,145,2305,518,3074,3200,580,1544,400,352,104,3],![4108,4144,145,769,518,3074,3200,580,3080,152,352,352,3],![4108,4144,145,2305,518,3074,3200,324,648,1296,608,104,3],![4108,4144,145,769,518,3074,1792,3076,2120,88,224,416,3]] m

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

private def A0 : Fin 3→V := ![3,6,10]
private def B0 : Fin 3→V := ![7,8,11]
private def routes0 : Fin 3→Fin 3→List V := ![![[3,0,12,1,4,2,7],[3,8],[3,11]],![[6,7],[6,8],[6,11]],![[10,9,7],[10,8],[10,5,11]]]
private def obstruction0 : K33Subdivision (model 0) where
  left := A0
  right := B0
  right_inj := by decide
  link := routes0
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A1 : Fin 3→V := ![3,10,11]
private def B1 : Fin 3→V := ![5,8,9]
private def routes1 : Fin 3→Fin 3→List V := ![![[3,0,12,1,5],[3,8],[3,9]],![[10,5],[10,8],[10,6,9]],![[11,5],[11,8],[11,7,2,4,9]]]
private def obstruction1 : K33Subdivision (model 1) where
  left := A1
  right := B1
  right_inj := by decide
  link := routes1
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A2 : Fin 3→V := ![4,6,10]
private def B2 : Fin 3→V := ![7,9,11]
private def routes2 : Fin 3→Fin 3→List V := ![![[4,2,7],[4,9],[4,1,12,0,3,11]],![[6,7],[6,9],[6,11]],![[10,8,7],[10,9],[10,5,11]]]
private def obstruction2 : K33Subdivision (model 2) where
  left := A2
  right := B2
  right_inj := by decide
  link := routes2
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A3 : Fin 3→V := ![4,6,10]
private def B3 : Fin 3→V := ![7,9,11]
private def routes3 : Fin 3→Fin 3→List V := ![![[4,2,7],[4,9],[4,1,12,0,3,11]],![[6,7],[6,9],[6,11]],![[10,7],[10,8,9],[10,5,11]]]
private def obstruction3 : K33Subdivision (model 3) where
  left := A3
  right := B3
  right_inj := by decide
  link := routes3
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A4 : Fin 3→V := ![1,6,8]
private def B4 : Fin 3→V := ![3,7,10]
private def routes4 : Fin 3→Fin 3→List V := ![![[1,12,0,3],[1,4,2,7],[1,5,10]],![[6,11,9,3],[6,7],[6,10]],![[8,3],[8,7],[8,10]]]
private def obstruction4 : K33Subdivision (model 4) where
  left := A4
  right := B4
  right_inj := by decide
  link := routes4
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A5 : Fin 3→V := ![1,6,8]
private def B5 : Fin 3→V := ![3,7,10]
private def routes5 : Fin 3→Fin 3→List V := ![![[1,12,0,3],[1,4,2,7],[1,5,10]],![[6,11,3],[6,7],[6,10]],![[8,3],[8,9,7],[8,10]]]
private def obstruction5 : K33Subdivision (model 5) where
  left := A5
  right := B5
  right_inj := by decide
  link := routes5
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A6 : Fin 3→V := ![3,10,11]
private def B6 : Fin 3→V := ![5,6,8]
private def routes6 : Fin 3→Fin 3→List V := ![![[3,0,12,1,5],[3,9,4,2,7,6],[3,8]],![[10,5],[10,6],[10,8]],![[11,5],[11,6],[11,8]]]
private def obstruction6 : K33Subdivision (model 6) where
  left := A6
  right := B6
  right_inj := by decide
  link := routes6
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A7 : Fin 3→V := ![3,7,9]
private def B7 : Fin 3→V := ![4,8,11]
private def routes7 : Fin 3→Fin 3→List V := ![![[3,0,12,1,4],[3,8],[3,11]],![[7,2,4],[7,8],[7,6,11]],![[9,4],[9,8],[9,10,5,11]]]
private def obstruction7 : K33Subdivision (model 7) where
  left := A7
  right := B7
  right_inj := by decide
  link := routes7
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A8 : Fin 3→V := ![5,6,7]
private def B8 : Fin 3→V := ![9,10,11]
private def routes8 : Fin 3→Fin 3→List V := ![![[5,1,12,0,3,9],[5,10],[5,11]],![[6,9],[6,10],[6,8,11]],![[7,2,4,9],[7,10],[7,11]]]
private def obstruction8 : K33Subdivision (model 8) where
  left := A8
  right := B8
  right_inj := by decide
  link := routes8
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
  · exact obstruction8.no_drawing P

#print axioms excluded
end CubicAttachment.ThirteenPort.Exclusions.B18
