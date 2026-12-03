import DagLeafTails
import Mathlib.Tactic.FinCases

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagTailIntersections
open DagDegreeSignatures DagLeafTails

namespace DagThreeTailModel
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open private outs outs_card from DagLeafTails

structure Three {n : ℕ} (G : Graph n) (d : ℕ) where
  a : Fin n
  b : Fin n
  l : Fin n
  ab : a≠b
  al : a≠l
  bl : b≠l
  emitting : tails G={a,b,l}
  da : outdeg G a=d
  db : outdeg G b=d
  dl : outdeg G l=1
  high : 1<d

def port {G : Graph n} {d : ℕ} (T : Three G d) (i : Fin 3) : Fin n :=
  if i=0 then T.a else if i=1 then T.b else T.l

@[simp] theorem port0 {G : Graph n} {d : ℕ} (T : Three G d) : port T 0=T.a := rfl
@[simp] theorem port1 {G : Graph n} {d : ℕ} (T : Three G d) : port T 1=T.b := rfl
@[simp] theorem port2 {G : Graph n} {d : ℕ} (T : Three G d) : port T 2=T.l := rfl

theorem port_inj {G : Graph n} {d : ℕ} (T : Three G d) : Function.Injective (port T) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [port,T.ab,T.al,T.bl,Ne.symm T.ab,Ne.symm T.al,Ne.symm T.bl] at *

theorem port_range {G : Graph n} {d : ℕ} (T : Three G d) {v : Fin n} :
    v∈tails G ↔ ∃ i,port T i=v := by
  rw [T.emitting]
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> simp [port] at h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

def pred {G : Graph n} {d : ℕ} (T : Three G d) (v : Fin n) : Finset (Fin 3) :=
  univ.filter (fun i=>G (port T i) v=true)

private def color {G : Graph n} {d : ℕ} (T : Three G d) (v : Fin n) :
    Fin 3 ⊕ Finset (Fin 3) :=
  if v=T.a then .inl 0 else if v=T.b then .inl 1 else if v=T.l then .inl 2 else .inr (pred T v)

private def rule : (Fin 3 ⊕ Finset (Fin 3)) → (Fin 3 ⊕ Finset (Fin 3)) → Bool
  | .inl i,.inr q => decide (i∈q)
  | _,_=>false

private theorem color_port {G : Graph n} {d : ℕ} (T : Three G d) (i : Fin 3) :
    color T (port T i)=Sum.inl i := by
  fin_cases i <;> simp [color,port,T.ab,T.al,T.bl,Ne.symm T.ab,Ne.symm T.al,Ne.symm T.bl]

private theorem color_outside {G : Graph n} {d : ℕ} (T : Three G d) (v : Fin n)
    (h : v∉tails G) : color T v=Sum.inr (pred T v) := by
  rw [T.emitting,mem_insert,mem_insert,mem_singleton] at h
  simp [color,not_or.mp h,(not_or.mp h).2 |> not_or.mp]

private theorem color_rule {G : Graph n} {d : ℕ} (T : Three G d)
    (gl : Loopless G) (gt : NoTwoStep G) : ∀ u v,G u v=rule (color T u) (color T v) := by
  intro u v
  by_cases ut : u∈tails G <;> by_cases vt : v∈tails G
  · obtain ⟨a,rfl⟩ := port_range T |>.mp ut
    obtain ⟨b,rfl⟩ := port_range T |>.mp vt
    simp [color_port,rule,no_incoming_to_tail gt vt]
  · obtain ⟨a,rfl⟩ := port_range T |>.mp ut
    rw [color_port,color_outside T v vt]
    simp [rule,pred]
  · obtain ⟨b,rfl⟩ := port_range T |>.mp vt
    simp [color_outside T u ut,color_port,rule,no_incoming_to_tail gt vt]
  · have e : G u v=false := Bool.eq_false_iff.mpr (fun x=>ut (edge_tail gl x))
    simp [color_outside T u ut,color_outside T v vt,rule,e]

theorem reconstruct_from_above {G H : Graph n} {d : ℕ}
    (TG : Three G d) (TH : Three H d)
    (gl : Loopless G) (gt : NoTwoStep G) (hl : Loopless H) (ht : NoTwoStep H)
    (e : Recv G≃Recv H)
    (above : ∀ p : Finset (Fin 3),
      aboveCount (Recv G) (pred TG) p=aboveCount (Recv H) (pred TH) p) : Iso G H := by
  classical
  let pull (v : Fin n) : Finset (Fin 3) :=
    if q : v∈Recv G then pred TH (e ⟨v,q⟩).val else ∅
  have transfer (p : Finset (Fin 3)) :
      aboveCount (Recv G) pull p=aboveCount (Recv H) (pred TH) p := by
    exact card_filter_iso e _ _ (fun x=>by simp [pull,x.prop])
  have reconstruct := exact_of_above (Recv G) (pred TG) pull univ
    (fun _ _=>subset_univ _) (fun _ _=>subset_univ _)
    (fun p _=>(above p).trans (transfer p).symm)
  have exactTrans (p : Finset (Fin 3)) :
      exactCount (Recv G) pull p=exactCount (Recv H) (pred TH) p := by
    exact card_filter_iso e _ _ (fun x=>by simp [pull,x.prop])
  apply iso_of_coloring (color TG) (color TH) rule (color_rule TG gl gt) (color_rule TH hl ht)
  rintro (i|q)
  · have classF {X : Graph n} (T : Three X d) :
        univ.filter (fun v=>color T v=Sum.inl i)={port T i} := by
      ext v
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      by_cases h : v∈tails X
      · obtain ⟨j,rfl⟩ := port_range T |>.mp h
        rw [color_port,Sum.inl.injEq,(port_inj T).eq_iff]
      · rw [color_outside T v h]
        simp only [reduceCtorEq, false_iff]
        intro e'
        exact h ((port_range T).mpr ⟨i,e'.symm⟩)
    rw [classF TG,classF TH,card_singleton,card_singleton]
  · have classR {X : Graph n} (T : Three X d) :
        univ.filter (fun v=>color T v=Sum.inr q)=(Recv X).filter (fun v=>pred T v=q) := by
      ext v
      by_cases h : v∈tails X
      · obtain ⟨j,rfl⟩ := port_range T |>.mp h
        simp [color_port,Recv,h]
      · simp [color_outside T v h,Recv,h]
    rw [classR TG,classR TH]
    exact (reconstruct q).trans (exactTrans q)

theorem singleton_above {G : Graph n} {d : ℕ} (T : Three G d)
    (gl : Loopless G) (gt : NoTwoStep G) (i : Fin 3) :
    aboveCount (Recv G) (pred T) {i}=outdeg G (port T i) := by
  rw [←outs_card gl]
  unfold aboveCount outs
  apply congrArg Finset.card
  ext v
  simp only [mem_filter,mem_univ,true_and,singleton_subset_iff,pred]
  exact ⟨And.right,fun p=>⟨edge_recv gt p,p⟩⟩

theorem pair_anchor_above {G : Graph n} {d : ℕ} (T : Three G d)
    (gl : Loopless G) (gt : NoTwoStep G) (i : Fin 3) :
    aboveCount (Recv G) (pred T) {i,2} =
      if G (port T i) (target gl gt T.l T.dl).val then 1 else 0 := by
  let v := target gl gt T.l T.dl
  have present (x : Fin n) : {i,2}⊆pred T x ↔ G (port T i) x=true ∧ G T.l x=true := by
    simp [pred,insert_subset_iff,singleton_subset_iff]
  have e : (Recv G).filter (fun x=>{i,2}⊆pred T x)=
      if G (port T i) v.val then {v.val} else ∅ := by
    ext x
    rw [mem_filter,present,target_property gl gt T.l T.dl]
    change (x∈Recv G ∧ (G (port T i) x=true ∧ x=v.val)) ↔
      x∈(if G (port T i) v.val then {v.val} else ∅)
    by_cases q : x=v.val
    · rw [q]
      by_cases h : G (port T i) v.val=true <;> simp [h,v.prop]
    · by_cases h : G (port T i) v.val=true <;> simp [q,h]
  unfold aboveCount
  rw [e]
  split <;> simp [v]

#print axioms reconstruct_from_above
end DagThreeTailModel
