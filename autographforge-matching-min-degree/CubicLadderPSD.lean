import OrdinaryForcingPSD
import CappedLadderForcing
import Normalized1816

namespace CubicLadderPSD
open SimpleGraph Finset CappedLadder
open AutoGraphForge373 (psd)

theorem psd_upper : psd G≤4 := by
  have existsSeed : {n | ∃ S : Finset V,Forces S ∧ S.card=n}.Nonempty :=
    ⟨_,univ,fun X base _ v=>base (mem_univ v),rfl⟩
  obtain ⟨S,good,sz⟩ := Nat.sInf_mem existsSeed
  have up : psd G≤S.card :=
    Nat.sInf_le (s:={n | ∃ T : Finset V,n=T.card ∧ AutoGraphForge373.PSDSet G T})
      ⟨S,rfl,OrdinaryForcingPSD.ordinary_to_psd G S good⟩
  change S.card=zero at sz
  rw [sz] at up
  exact up.trans zero_upper

theorem row5397_5398 :
    G.Connected ∧ G.IsRegularOfDegree 3 ∧ 2*psd G<connZero+1 := by
  have s := psd_upper
  have l := conn_lower
  exact ⟨connected,cubic,by omega⟩

private theorem residue_eq : CographResidue1816.residue G=9 := by
  classical
  have listing : CographResidue1816.degreeList G=List.replicate 34 3 := by
    unfold CographResidue1816.degreeList
    have mapEq : List.map (fun v : V=>G.degree v) = List.map (fun _ : V=>(3:ℕ)) :=
      congrArg List.map (funext cubic)
    rw [mapEq]
    change List.map (Function.const V (3:ℕ)) (univ : Finset V).toList = _
    rw [List.map_const,Finset.length_toList,card_univ,Fintype.card_fin]
  unfold CographResidue1816.residue
  rw [listing]
  decide

theorem row5400 :
    G.Connected ∧ G.IsRegularOfDegree 3 ∧
      4*psd G<CographResidue1816.residue G+9 := by
  have b := psd_upper
  exact ⟨connected,cubic,by rw [residue_eq]; omega⟩

#print axioms row5397_5398
#print axioms row5400
end CubicLadderPSD
