import PendantPower
import BurningUpper
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A legal ten-round burn; one certified integer height for each ignition. -/
namespace BurningForts
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
abbrev W := V 25
private def source : Fin 10→W := ![(3, 0),(9, 0),(14, 0),(18, 0),(21, 0),(23, 0),(24, 0),(0, 3),(0, 4),(6, 4)]
private def owner : Fin 25→Fin 10 := ![0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,4,4,4,5,6]
private def data : Fin 10 → Fin 150 → ℕ :=
  ![![6,5,6,7,8,8,4,3,4,5,6,6,2,1,2,3,4,4,0,1,1,2,3,3,2,3,3,4,5,5,4,5,5,6,7,7,6,7,7,8,9,9,8,9,9,10,11,11,10,11,11,12,13,13,12,13,13,14,15,15,14,15,15,16,17,17,16,17,17,18,19,19,18,19,19,20,21,21,20,21,21,22,23,23,22,23,23,24,25,25,24,25,25,26,27,27,26,27,27,28,29,29,28,29,29,30,31,31,30,31,31,32,33,33,32,33,33,34,35,35,34,35,35,36,37,37,36,37,37,38,39,39,38,39,39,40,41,41,40,41,41,42,43,43,42,43,43,44,45,45],![18,17,18,19,20,20,16,15,16,17,18,18,14,13,14,15,16,16,12,11,12,13,14,14,10,9,10,11,12,12,8,7,8,9,10,10,6,5,6,7,8,8,4,3,4,5,6,6,2,1,2,3,4,4,0,1,1,2,3,3,2,3,3,4,5,5,4,5,5,6,7,7,6,7,7,8,9,9,8,9,9,10,11,11,10,11,11,12,13,13,12,13,13,14,15,15,14,15,15,16,17,17,16,17,17,18,19,19,18,19,19,20,21,21,20,21,21,22,23,23,22,23,23,24,25,25,24,25,25,26,27,27,26,27,27,28,29,29,28,29,29,30,31,31,30,31,31,32,33,33],![28,27,28,29,30,30,26,25,26,27,28,28,24,23,24,25,26,26,22,21,22,23,24,24,20,19,20,21,22,22,18,17,18,19,20,20,16,15,16,17,18,18,14,13,14,15,16,16,12,11,12,13,14,14,10,9,10,11,12,12,8,7,8,9,10,10,6,5,6,7,8,8,4,3,4,5,6,6,2,1,2,3,4,4,0,1,1,2,3,3,2,3,3,4,5,5,4,5,5,6,7,7,6,7,7,8,9,9,8,9,9,10,11,11,10,11,11,12,13,13,12,13,13,14,15,15,14,15,15,16,17,17,16,17,17,18,19,19,18,19,19,20,21,21,20,21,21,22,23,23],![36,35,36,37,38,38,34,33,34,35,36,36,32,31,32,33,34,34,30,29,30,31,32,32,28,27,28,29,30,30,26,25,26,27,28,28,24,23,24,25,26,26,22,21,22,23,24,24,20,19,20,21,22,22,18,17,18,19,20,20,16,15,16,17,18,18,14,13,14,15,16,16,12,11,12,13,14,14,10,9,10,11,12,12,8,7,8,9,10,10,6,5,6,7,8,8,4,3,4,5,6,6,2,1,2,3,4,4,0,1,1,2,3,3,2,3,3,4,5,5,4,5,5,6,7,7,6,7,7,8,9,9,8,9,9,10,11,11,10,11,11,12,13,13,12,13,13,14,15,15],![42,41,42,43,44,44,40,39,40,41,42,42,38,37,38,39,40,40,36,35,36,37,38,38,34,33,34,35,36,36,32,31,32,33,34,34,30,29,30,31,32,32,28,27,28,29,30,30,26,25,26,27,28,28,24,23,24,25,26,26,22,21,22,23,24,24,20,19,20,21,22,22,18,17,18,19,20,20,16,15,16,17,18,18,14,13,14,15,16,16,12,11,12,13,14,14,10,9,10,11,12,12,8,7,8,9,10,10,6,5,6,7,8,8,4,3,4,5,6,6,2,1,2,3,4,4,0,1,1,2,3,3,2,3,3,4,5,5,4,5,5,6,7,7,6,7,7,8,9,9],![46,45,46,47,48,48,44,43,44,45,46,46,42,41,42,43,44,44,40,39,40,41,42,42,38,37,38,39,40,40,36,35,36,37,38,38,34,33,34,35,36,36,32,31,32,33,34,34,30,29,30,31,32,32,28,27,28,29,30,30,26,25,26,27,28,28,24,23,24,25,26,26,22,21,22,23,24,24,20,19,20,21,22,22,18,17,18,19,20,20,16,15,16,17,18,18,14,13,14,15,16,16,12,11,12,13,14,14,10,9,10,11,12,12,8,7,8,9,10,10,6,5,6,7,8,8,4,3,4,5,6,6,2,1,2,3,4,4,0,1,1,2,3,3,2,3,3,4,5,5],![48,47,48,49,50,50,46,45,46,47,48,48,44,43,44,45,46,46,42,41,42,43,44,44,40,39,40,41,42,42,38,37,38,39,40,40,36,35,36,37,38,38,34,33,34,35,36,36,32,31,32,33,34,34,30,29,30,31,32,32,28,27,28,29,30,30,26,25,26,27,28,28,24,23,24,25,26,26,22,21,22,23,24,24,20,19,20,21,22,22,18,17,18,19,20,20,16,15,16,17,18,18,14,13,14,15,16,16,12,11,12,13,14,14,10,9,10,11,12,12,8,7,8,9,10,10,6,5,6,7,8,8,4,3,4,5,6,6,2,1,2,3,4,4,0,1,1,2,3,3],![2,2,1,0,1,1,3,4,4,5,6,6,5,6,6,7,8,8,7,8,8,9,10,10,9,10,10,11,12,12,11,12,12,13,14,14,13,14,14,15,16,16,15,16,16,17,18,18,17,18,18,19,20,20,19,20,20,21,22,22,21,22,22,23,24,24,23,24,24,25,26,26,25,26,26,27,28,28,27,28,28,29,30,30,29,30,30,31,32,32,31,32,32,33,34,34,33,34,34,35,36,36,35,36,36,37,38,38,37,38,38,39,40,40,39,40,40,41,42,42,41,42,42,43,44,44,43,44,44,45,46,46,45,46,46,47,48,48,47,48,48,49,50,50,49,50,50,51,52,52],![3,3,2,1,0,1,4,5,5,6,7,7,6,7,7,8,9,9,8,9,9,10,11,11,10,11,11,12,13,13,12,13,13,14,15,15,14,15,15,16,17,17,16,17,17,18,19,19,18,19,19,20,21,21,20,21,21,22,23,23,22,23,23,24,25,25,24,25,25,26,27,27,26,27,27,28,29,29,28,29,29,30,31,31,30,31,31,32,33,33,32,33,33,34,35,35,34,35,35,36,37,37,36,37,37,38,39,39,38,39,39,40,41,41,40,41,41,42,43,43,42,43,43,44,45,45,44,45,45,46,47,47,46,47,47,48,49,49,48,49,49,50,51,51,50,51,51,52,53,53],![15,14,15,16,17,17,13,12,13,14,15,15,11,10,11,12,13,13,9,8,9,10,11,11,7,6,7,8,9,9,5,4,5,6,7,7,3,3,2,1,0,1,4,5,5,6,7,7,6,7,7,8,9,9,8,9,9,10,11,11,10,11,11,12,13,13,12,13,13,14,15,15,14,15,15,16,17,17,16,17,17,18,19,19,18,19,19,20,21,21,20,21,21,22,23,23,22,23,23,24,25,25,24,25,25,26,27,27,26,27,27,28,29,29,28,29,29,30,31,31,30,31,31,32,33,33,32,33,33,34,35,35,34,35,35,36,37,37,36,37,37,38,39,39,38,39,39,40,41,41]]

private def encode (a : W) : Fin 150 :=
  ⟨6*a.1.val+a.2.val,by have := a.1.isLt; have := a.2.isLt; omega⟩
private def labels (t : Fin 10) (a : W) : ℕ := data t (encode a)

private theorem inside_steps :
    ∀ t : Fin 10,∀ j : Fin 25,∀ a b : Fin 6,localAdj a b →
      labels t (j,b)≤labels t (j,a)+1 := by
  intro t
  fin_cases t <;> decide

private theorem spine_steps :
    ∀ t : Fin 10,∀ j : Fin 24,
      labels t (j.succ,0)≤labels t (j.castSucc,1)+1 ∧
        labels t (j.castSucc,1)≤labels t (j.succ,0)+1 := by decide

private theorem legal_step (t : Fin 10) (a b : W) (h : (G 25).Adj a b) :
    labels t b≤labels t a+1 := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  rcases h with ⟨e,z⟩|⟨d,e,f⟩|⟨d,e,f⟩
  · have eq : i=j := e
    subst j
    exact inside_steps t i a b z
  · have e : a=1 := e
    have f : b=0 := f
    subst a; subst b
    change i.val+1=j.val at d
    let h : Fin 24 := ⟨i.val,by have := j.isLt; omega⟩
    have dx : i=h.castSucc := Fin.ext rfl
    have dy : j=h.succ := Fin.ext d.symm
    rw [dx,dy]
    exact (spine_steps t h).1
  · have e : a=0 := e
    have f : b=1 := f
    subst a; subst b
    change j.val+1=i.val at d
    let h : Fin 24 := ⟨j.val,by have := i.isLt; omega⟩
    have dx : j=h.castSucc := Fin.ext rfl
    have dy : i=h.succ := Fin.ext d.symm
    rw [dx,dy]
    exact (spine_steps t h).2
private theorem zero_start (t : Fin 10) : labels t (source t)=0 := by
  revert t
  decide
private theorem separation :
    ∀ i j : Fin 10,i.val<j.val → j.val-i.val≤labels i (source j) := by decide
private theorem assign_cover :
    ∀ j : Fin 25, (source (owner j)).2=0 ∧
      2*((j.val-(source (owner j)).1.val)+((source (owner j)).1.val-j.val))+3≤9-(owner j).val := by decide

private theorem walk_lower (t : Fin 10) {a b : W} (p : (G 25).Walk a b) :
    labels t b≤labels t a+p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have H := legal_step t a b e
    simp only [Walk.length_cons]
    omega

theorem legal_schedule :
    ∃ src : Fin 10→W,(∀ v,∃ i : Fin 10,(G 25).dist v (src i)≤9-i.val) ∧
      ∀ i j : Fin 10,i.val<j.val → j.val-i.val≤(G 25).dist (src i) (src j) := by
  refine ⟨source,?_,?_⟩
  · rintro ⟨j,a⟩
    refine ⟨owner j,?_⟩
    obtain ⟨z,l⟩ := assign_cover j
    have e : source (owner j)=((source (owner j)).1,0) := Prod.ext rfl z
    calc
      _ = (G 25).dist (j,a) ((source (owner j)).1,0) := congrArg _ e
      _ ≤ _ := (center_bound j _ a).trans l
  · intro i j ij
    obtain ⟨p,hp⟩ := (conn (by decide : 0<25)).exists_walk_length_eq_dist (source i) (source j)
    have H := walk_lower i p
    rw [zero_start,hp,zero_add] at H
    exact (separation i j ij).trans H

theorem ten_burns : BurningUpper.BurnsIn (G 25) 10 := by
  obtain ⟨src,cover,sep⟩ := legal_schedule
  refine ⟨src,fun v=>?_⟩
  obtain ⟨i,hi⟩ := cover v
  refine ⟨i,?_⟩
  rw [← ((conn (by decide : 0<25)) v (src i)).coe_dist_eq_edist]
  exact_mod_cast hi

noncomputable def powerNumber : ℕ :=
  sInf {n | ∃ S : Finset W,S.card=n ∧ PowerBurn.PowerDominates (G 25) S}

theorem power_at_least_26 : 26≤powerNumber := by
  have P : PowerBurn.PowerDominates (G 25) (univ : Finset W) :=
    fun a=>⟨0,Or.inl (mem_univ _)⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem (s:={n | ∃ S : Finset W,S.card=n ∧ PowerBurn.PowerDominates (G 25) S})
    ⟨Fintype.card W,univ,card_univ,P⟩
  have q := power_lower (by decide : 0<25) h
  change S.card=powerNumber at hs
  exact hs ▸ q

theorem universal_row_546 :
    2*BurningUpper.burning (G 25)+6≤powerNumber := by
  have h : BurningUpper.burning (G 25)≤10 := Nat.sInf_le ten_burns
  have j := power_at_least_26
  omega

#print axioms legal_schedule
#print axioms universal_row_546
end BurningForts
