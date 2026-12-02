import K33SubdivisionParity

/-! Explicit Kuratowski certificates for a finite candidate list.
This does not assert that the list exhausts all nonplanar candidates. -/
namespace CubicAttachment.ThirteenPort.Exclusions.B108
open Finset SimpleGraph ParitySegments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 13
abbrev Model := Fin 9

def masks (m : Model) : V→ℕ := ![![4108,4144,769,3073,770,3074,1408,2624,84,148,104,168,3],![4108,4144,769,1281,2562,3074,2432,1600,76,148,168,112,3],![4108,4144,769,769,3074,3074,896,3136,76,76,176,176,3],![4108,4144,769,769,3074,3074,1408,2624,76,140,112,176,3],![4108,4144,1281,2561,770,3074,896,3136,84,88,164,168,3],![4108,4144,1281,2561,770,3074,2432,1600,84,152,164,104,3],![4108,4116,35,193,770,3076,776,3080,1104,2128,416,672,3],![4108,4116,35,193,770,3076,1288,1544,2128,2192,224,800,3],![4108,4116,35,193,770,3076,1288,2568,2128,1168,608,416,3]] m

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

private def A0 : Fin 3→V := ![1,10,11]
private def B0 : Fin 3→V := ![3,5,9]
private def routes0 : Fin 3→Fin 3→List V := ![![[1,12,0,3],[1,5],[1,4,9]],![[10,3],[10,5],[10,6,8,2,9]],![[11,3],[11,5],[11,7,9]]]
private def obstruction0 : K33Subdivision (model 0) where
  left := A0
  right := B0
  right_inj := by decide
  link := routes0
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A1 : Fin 3→V := ![5,6,9]
private def B1 : Fin 3→V := ![7,8,11]
private def routes1 : Fin 3→Fin 3→List V := ![![[5,10,7],[5,1,12,0,3,8],[5,11]],![[6,7],[6,8],[6,11]],![[9,7],[9,2,8],[9,4,11]]]
private def obstruction1 : K33Subdivision (model 1) where
  left := A1
  right := B1
  right_inj := by decide
  link := routes1
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A2 : Fin 3→V := ![1,10,11]
private def B2 : Fin 3→V := ![4,5,7]
private def routes2 : Fin 3→Fin 3→List V := ![![[1,4],[1,5],[1,12,0,3,9,2,8,6,7]],![[10,4],[10,5],[10,7]],![[11,4],[11,5],[11,7]]]
private def obstruction2 : K33Subdivision (model 2) where
  left := A2
  right := B2
  right_inj := by decide
  link := routes2
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A3 : Fin 3→V := ![1,10,11]
private def B3 : Fin 3→V := ![4,5,9]
private def routes3 : Fin 3→Fin 3→List V := ![![[1,4],[1,5],[1,12,0,3,9]],![[10,4],[10,5],[10,6,8,2,9]],![[11,4],[11,5],[11,7,9]]]
private def obstruction3 : K33Subdivision (model 3) where
  left := A3
  right := B3
  right_inj := by decide
  link := routes3
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A4 : Fin 3→V := ![0,6,11]
private def B4 : Fin 3→V := ![1,3,7]
private def routes4 : Fin 3→Fin 3→List V := ![![[0,12,1],[0,3],[0,2,10,7]],![[6,8,4,1],[6,9,3],[6,7]],![[11,5,1],[11,3],[11,7]]]
private def obstruction4 : K33Subdivision (model 4) where
  left := A4
  right := B4
  right_inj := by decide
  link := routes4
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A5 : Fin 3→V := ![5,7,8]
private def B5 : Fin 3→V := ![6,9,10]
private def routes5 : Fin 3→Fin 3→List V := ![![[5,11,6],[5,1,12,0,3,9],[5,10]],![[7,6],[7,9],[7,10]],![[8,6],[8,4,9],[8,2,10]]]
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
private def B6 : Fin 3→V := ![5,7,9]
private def routes6 : Fin 3→Fin 3→List V := ![![[3,0,12,1,2,5],[3,7],[3,6,9]],![[10,5],[10,7],[10,8,4,9]],![[11,5],[11,7],[11,9]]]
private def obstruction6 : K33Subdivision (model 6) where
  left := A6
  right := B6
  right_inj := by decide
  link := routes6
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A7 : Fin 3→V := ![3,9,10]
private def B7 : Fin 3→V := ![5,6,7]
private def routes7 : Fin 3→Fin 3→List V := ![![[3,0,12,1,2,5],[3,6],[3,7]],![[9,11,5],[9,4,8,6],[9,7]],![[10,5],[10,6],[10,7]]]
private def obstruction7 : K33Subdivision (model 7) where
  left := A7
  right := B7
  right_inj := by decide
  link := routes7
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def A8 : Fin 3→V := ![3,9,11]
private def B8 : Fin 3→V := ![5,7,8]
private def routes8 : Fin 3→Fin 3→List V := ![![[3,0,12,1,2,5],[3,7],[3,6,8]],![[9,10,5],[9,7],[9,4,8]],![[11,5],[11,7],[11,8]]]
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
end CubicAttachment.ThirteenPort.Exclusions.B108
