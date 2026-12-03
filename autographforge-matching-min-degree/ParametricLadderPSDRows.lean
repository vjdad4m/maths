import ParametricLadderConnected
import OrdinaryForcingPSD
import OuterTreeSize
import RestrainedOrderBasis
import CubicLadderPSD

namespace ParametricLadderPSDRows
open SimpleGraph MatchingTotal Finset TwinCappedLadder
open MaximumMatchingAugment.OuterConnectedIndependence (dominates_card_bound)
open MaximumMatchingAugment.NonplanarRestrainedOrder (Restrained number)
open AutoGraphForge373 (psd)
open private seed from ParametricLadderForcing
open private residue_eq from CubicLadderPSD
set_option linter.unusedSectionVars false

theorem psd_bound (n : ℕ) (p : 0<n) : psd (G n)≤4 := by
  have b : psd (G n)≤(seed n).card :=
    Nat.sInf_le (s:={m | ∃ S : Finset (V n),m=S.card ∧ AutoGraphForge373.PSDSet (G n) S})
      ⟨seed n,rfl,OrdinaryForcingPSD.ordinary_to_psd (G n) _ (seed_forces n p)⟩
  have c : (seed n).card≤4 := by
    unfold seed
    calc _ ≤ ({leftTwin n true,leftPort n false,rightTwin n false} : Finset (V n)).card+1 := card_insert_le ..
         _ ≤ (({leftPort n false,rightTwin n false}:Finset (V n)).card+1)+1 :=
           Nat.add_le_add_right (card_insert_le ..) _
         _ ≤ 4 := by
           have h := card_insert_le (leftPort n false) ({rightTwin n false}:Finset (V n))
           rw [card_singleton] at h
           omega
  exact b.trans c

theorem diameter_bound (n : ℕ) : n+3≤(G n).diam := by
  have h {u v : V n} (w : (G n).Walk u v) : v.1.val≤u.1.val+w.length := by
    induction w with
    | nil => simp
    | @cons a b c e p ih =>
      have x := level_step a b e
      rw [Walk.length_cons]
      omega
  obtain ⟨w,sz⟩ := (connected n (leftTwin n false) (rightTwin n false)).exists_walk_length_eq_dist
  have bound := h w
  rw [sz] at bound
  change n+3≤0+_ at bound
  have nt := (connected_iff_ediam_ne_top (G:=G n)).mp (connected n)
  exact (by simpa using bound : n+3≤(G n).dist (leftTwin n false) (rightTwin n false)).trans
    (dist_le_diam nt)

theorem row5450 (n : ℕ) (h : 5≤n) :
    (G n).Connected ∧ (G n).IsRegularOfDegree 3 ∧ 2*psd (G n)≤(G n).diam := by
  have a := psd_bound n (by omega)
  have b := diameter_bound n
  exact ⟨connected n,cubic n (by omega),by omega⟩

private theorem restrained_lower (n : ℕ) (hn : 12≤n) : 8≤number (G n) := by
  have ex : {m | ∃ S : Finset (V n),S.card=m ∧ Restrained (G n) S}.Nonempty :=
    ⟨_,univ,rfl,fun x no=>(no (mem_univ x)).elim⟩
  obtain ⟨S,sz,g⟩ := Nat.sInf_mem ex
  have dom : Dominates (G n) S := by
    intro v
    by_cases inS : v∈S
    · exact .inl inS
    · exact .inr (g v inS).1
  have low := dominates_card_bound (G n) (fun v=>(cubic n (by omega) v).le) dom
  have top := card_le_univ S
  rw [card_compl,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at low
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at top
  change S.card=number (G n) at sz
  omega

theorem row5451 (n : ℕ) (h : 12≤n) :
    (G n).Connected ∧ (G n).IsRegularOfDegree 3 ∧ 2*psd (G n)≤number (G n) := by
  have a := psd_bound n (by omega)
  have b := restrained_lower n h
  exact ⟨connected n,cubic n (by omega),by omega⟩

theorem row5473 (n : ℕ) (h : 4≤n) :
    (G n).Connected ∧ (G n).IsRegularOfDegree 3 ∧ 4*power n<connZero n+1 := by
  have a := power_upper n (by omega)
  have b := conn_lower n
  exact ⟨connected n,cubic n (by omega),by omega⟩

theorem row5474 : CappedLadder.G.Connected ∧ CappedLadder.G.IsRegularOfDegree 3 ∧
    4*CappedLadder.power<CographResidue1816.residue CappedLadder.G+1 := by
  have a := CappedLadder.power_upper
  have b := residue_eq
  exact ⟨CappedLadder.connected,CappedLadder.cubic,by omega⟩

noncomputable def capAnnihilation :=
  sSup {n | ∃ S : Finset CappedLadder.V,
    (∑ v∈S,CappedLadder.G.degree v)≤CappedLadder.G.edgeFinset.card ∧ S.card=n}

private theorem cap_annihilation_lower : 17≤capAnnihilation := by
  let S := (univ : Finset CappedLadder.V).filter (fun v=>v.val<17)
  have ex : 17∈{n | ∃ S : Finset CappedLadder.V,
      (∑ v∈S,CappedLadder.G.degree v)≤CappedLadder.G.edgeFinset.card ∧ S.card=n} :=
    ⟨S,by decide +kernel,by decide⟩
  have B : BddAbove {n | ∃ S : Finset CappedLadder.V,
      (∑ v∈S,CappedLadder.G.degree v)≤CappedLadder.G.edgeFinset.card ∧ S.card=n} := by
    refine ⟨34,?_⟩
    rintro n ⟨T,_,rfl⟩
    exact (card_le_univ T).trans (by decide)
  exact le_csSup B ex

theorem row5475 : CappedLadder.G.Connected ∧ CappedLadder.G.IsRegularOfDegree 3 ∧
    8*CappedLadder.power<capAnnihilation+2 := by
  have a := CappedLadder.power_upper
  have b := cap_annihilation_lower
  exact ⟨CappedLadder.connected,CappedLadder.cubic,by omega⟩

#print axioms row5450
#print axioms row5451
#print axioms row5473
#print axioms row5474
#print axioms row5475
end ParametricLadderPSDRows
