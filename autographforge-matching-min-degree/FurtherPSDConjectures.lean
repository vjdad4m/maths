import CubicLadderPSD
import FourCliqueTailPSD
import OuterTreeSize

namespace FurtherPSDConjectures
open SimpleGraph MatchingTotal Finset
open AutoGraphForge373 (psd)
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open MaximumMatchingAugment.OuterConnectedIndependence (dominates_card_bound)
open private subtotal_lower from FourCliqueTailPSD
open private chooseMin from OuterTreeSize

theorem row5415 : FourCliqueTailPSD.graph.Connected ∧ ¬FourCliqueTailPSD.graph.CliqueFree 4 ∧
    4*psd FourCliqueTailPSD.graph<3*SubTotalSlater.subTotalNumber FourCliqueTailPSD.graph := by
  have a := FourCliqueTailPSD.psd_bound
  have b := subtotal_lower
  exact ⟨FourCliqueTailPSD.connected,FourCliqueTailPSD.has_four,by omega⟩

namespace Ladder
open CappedLadder

theorem rows5416_5417 : G.Connected ∧ G.IsRegularOfDegree 3 ∧
    5*psd G<3*connZero := by
  have a := CubicLadderPSD.psd_upper
  have b := conn_lower
  exact ⟨connected,cubic,by omega⟩

theorem has_outer : ∃ S,OuterConnected G S := by
  let S := (univ : Finset V).erase 0
  refine ⟨S,?_,?_⟩
  · intro a
    by_cases v : a=0
    · subst a
      exact .inr ⟨1,by decide,by decide⟩
    · exact .inl (mem_erase.mpr ⟨v,mem_univ _⟩)
  · have eq : {v : V | v∉S}=({0}:Set V) := by ext v; simp [S]
    rw [eq]
    have : Nonempty ↥({0}:Set V) := ⟨⟨0,rfl⟩⟩
    exact Connected.of_subsingleton

theorem outer_lower : 9≤outerNumber G := by
  obtain ⟨D,s,ok⟩ := chooseMin G has_outer
  have d := dominates_card_bound G (fun v=>(cubic v).le) ok.1
  rw [card_compl,Fintype.card_fin] at d
  have b := card_le_univ D
  rw [Fintype.card_fin] at b
  omega

theorem row5437 : G.Connected ∧ G.IsRegularOfDegree 3 ∧
    2*psd G≤outerNumber G+1 := by
  have a := CubicLadderPSD.psd_upper
  have b := outer_lower
  exact ⟨connected,cubic,by omega⟩

end Ladder
#print axioms row5415
#print axioms Ladder.rows5416_5417
#print axioms Ladder.row5437
end FurtherPSDConjectures
