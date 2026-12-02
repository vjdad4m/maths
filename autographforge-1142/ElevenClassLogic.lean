import ElevenSort
import RupLite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Count

namespace CubicAttachment.ElevenPort
open Finset SimpleGraph Std.Sat
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev Atom := Fin 28
abbrev Model := Fin 23

def Inner (v : V) : Prop := 2≤v.val ∧ v.val<10
instance (v : V) : Decidable (Inner v) := by unfold Inner; infer_instance

def pair (i : Atom) : V×V := ![(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)] i
def atom (v w : V) : Atom := ![![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,2,3,4,5,6,0],![0,0,0,0,7,8,9,10,11,12,0],![0,0,0,0,0,13,14,15,16,17,0],![0,0,0,0,0,0,18,19,20,21,0],![0,0,0,0,0,0,0,22,23,24,0],![0,0,0,0,0,0,0,0,25,26,0],![0,0,0,0,0,0,0,0,0,27,0],![0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0]] v w
def incident : V→List Atom := ![[],[],[0,1,2,3,4,5,6],[0,7,8,9,10,11,12],[1,7,13,14,15,16,17],[2,8,13,18,19,20,21],[3,9,14,18,22,23,24],[4,10,15,19,22,25,26],[5,11,16,20,23,25,27],[6,12,17,21,24,26,27],[]]

theorem atom_pair : ∀ a b : V,Inner a→Inner b→a.val<b.val→pair (atom a b)=(a,b) := by decide
theorem pair_inside : ∀ i : Atom,Inner (pair i).1 ∧ Inner (pair i).2 ∧ (pair i).1.val<(pair i).2.val := by decide

def masks (m : Model) : V→ℕ := ![![1036,1036,19,35,196,776,784,784,224,224,3],![1036,1044,35,81,138,772,776,784,224,224,3],![1036,1060,19,81,140,770,776,784,224,224,3],![1036,1044,35,193,322,388,536,552,560,448,3],![1036,1044,35,193,322,644,536,296,656,352,3],![1044,1060,11,196,321,642,536,296,656,352,3],![1036,1072,49,193,262,518,776,776,208,224,3],![1036,1216,49,49,268,524,770,770,208,224,3],![1036,1072,81,161,262,522,388,584,592,416,3],![1036,1104,49,161,262,524,386,584,592,416,3],![1036,1072,81,161,262,522,644,328,656,352,3],![1036,1104,49,161,262,524,642,328,656,352,3],![1092,1288,25,38,164,536,641,336,642,352,3],![1060,1664,25,100,196,265,536,274,672,322,3],![1552,1312,56,196,69,134,280,552,578,385,3],![1296,1664,56,196,69,388,536,42,545,322,3],![1036,1072,81,161,262,522,772,776,208,224,3],![1036,1104,49,161,262,524,770,776,208,224,3],![1036,1072,81,385,134,770,772,536,104,224,3],![1036,1408,49,81,140,772,776,530,98,224,3],![1060,1792,25,100,388,137,776,560,82,194,3],![1284,1568,25,100,164,26,776,784,193,194,3],![1036,1072,193,769,322,642,532,292,152,104,3]] m

def bit (m : Model) (a b : V) : Bool := (masks m a).testBit b.val

def model (m : Model) : SimpleGraph V where
  Adj a b := bit m a b=true
  symm := ⟨by have A : ∀ a b : V,bit m a b=bit m b a := by decide +revert
              intro a b h; rw [A]; exact h⟩
  loopless := ⟨by have A : ∀ a : V,bit m a a=false := by decide +revert
                  intro a e; rw [A] at e; contradiction⟩

instance (m : Model) : DecidableRel (model m).Adj :=
  fun a b=>inferInstanceAs (Decidable (bit m a b=true))

def assignment (H : SimpleGraph V) [DecidableRel H.Adj] (i : Atom) : Bool :=
  decide (H.Adj (pair i).1 (pair i).2)

def bump (b : Bool) : ℕ := if b then 1 else 0
def tally (b : List Bool) : ℕ := b.foldr (fun z k=>bump z+k) 0

private theorem bump_decide (P : Prop) [Decidable P] :
    bump (decide P)=(if P then 1 else 0) := by
  by_cases h : P <;> simp [bump,h]

def ban (es : List Atom) (bs : List Bool) : List (Literal Atom) :=
  List.zipWith (fun i b=>(i,!b)) es bs

theorem clause_if_ne (a : Atom→Bool) {es : List Atom} {bs : List Bool}
    (len : es.length=bs.length) (diff : es.map a≠bs) :
    CNF.Clause.eval a (ban es bs)=true := by
  induction es generalizing bs with
  | nil =>
    have eq : bs=[] := List.length_eq_zero_iff.mp len.symm
    exact False.elim (diff (by simp [eq]))
  | cons i es ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have len' : es.length=bs.length := by simpa using len
      change ((a i == !b) || CNF.Clause.eval a (ban es bs))=true
      by_cases eq : a i=b
      · have diff' : es.map a≠bs := fun f=>diff (by simp [eq,f])
        simp [ih len' diff']
      · cases q : a i <;> cases b <;> simp_all

private theorem sumEleven (f : V→ℕ) :
    (∑ i : V,f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10 := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_eight]
  rfl

def target (c : Fin 3) (v : V) : ℕ :=
  3-(if v=2∨v=3 then 1 else 0)-(if v=(BTargets c).1∨v=(BTargets c).2 then 1 else 0)

def TriFree (H : SimpleGraph V) : Prop :=
  ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c

theorem tally_degree (H : SimpleGraph V) [DecidableRel H.Adj] (c : Fin 3)
    (fixed : Fixed H c) (port : PortAnchored H) (degree : DegreeAnchored H)
    (v : V) (vr : Inner v) :
    tally ((incident v).map (assignment H))=target c v := by
  have D (x : V) : H.degree x = ∑ i : V,if H.Adj x i then 1 else 0 := by
    rw [←card_neighborFinset_eq_degree,card_eq_sum_ones,←sum_filter]
    congr 1
    ext y; simp [mem_neighborFinset]
  have F0 (x : V) : H.Adj x 0 ↔ x=10∨x=2∨x=3 := by rw [H.adj_comm,fixed.1]
  have F1 (x : V) : H.Adj x 1 ↔ x=10∨x=(BTargets c).1∨x=(BTargets c).2 := by rw [H.adj_comm,fixed.2]
  have FP (x : V) : H.Adj x 10 ↔ x=0∨x=1 := by rw [H.adj_comm,port]
  have hd := degree v
  have notPort : v≠10 := fun e=> (by rw [e] at vr; exact (by decide : ¬Inner 10) vr)
  rw [D,if_neg notPort,sumEleven] at hd
  fin_cases v <;> try exact False.elim ((by decide : ¬Inner _) vr)
  · change (if H.Adj 2 0 then (1:ℕ) else 0)+(if H.Adj 2 1 then (1:ℕ) else 0)+(if H.Adj 2 2 then (1:ℕ) else 0)+(if H.Adj 2 3 then (1:ℕ) else 0)+(if H.Adj 2 4 then (1:ℕ) else 0)+(if H.Adj 2 5 then (1:ℕ) else 0)+(if H.Adj 2 6 then (1:ℕ) else 0)+(if H.Adj 2 7 then (1:ℕ) else 0)+(if H.Adj 2 8 then (1:ℕ) else 0)+(if H.Adj 2 9 then (1:ℕ) else 0)+(if H.Adj 2 10 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 2) rfl rfl,if_congr (F1 2) rfl rfl] at hd
    have q : ¬H.Adj 2 10 := fun e=>(by decide : ¬(((2:V)=0)∨((2:V)=1))) ((FP 2).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (2:V)≠10 by decide,false_or] at hd
    change tally (List.map (assignment H) [0,1,2,3,4,5,6]) = target c 2
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 3 then (1:ℕ) else 0)+((if H.Adj 2 4 then (1:ℕ) else 0)+((if H.Adj 2 5 then (1:ℕ) else 0)+((if H.Adj 2 6 then (1:ℕ) else 0)+((if H.Adj 2 7 then (1:ℕ) else 0)+((if H.Adj 2 8 then (1:ℕ) else 0)+((if H.Adj 2 9 then (1:ℕ) else 0)+(0)))))))=target c 2
    unfold target
    by_cases h0 : (2:V)=2∨(2:V)=3 <;>
      by_cases h1 : (2:V)=(BTargets c).1∨(2:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 3 0 then (1:ℕ) else 0)+(if H.Adj 3 1 then (1:ℕ) else 0)+(if H.Adj 3 2 then (1:ℕ) else 0)+(if H.Adj 3 3 then (1:ℕ) else 0)+(if H.Adj 3 4 then (1:ℕ) else 0)+(if H.Adj 3 5 then (1:ℕ) else 0)+(if H.Adj 3 6 then (1:ℕ) else 0)+(if H.Adj 3 7 then (1:ℕ) else 0)+(if H.Adj 3 8 then (1:ℕ) else 0)+(if H.Adj 3 9 then (1:ℕ) else 0)+(if H.Adj 3 10 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 3) rfl rfl,if_congr (F1 3) rfl rfl] at hd
    have q : ¬H.Adj 3 10 := fun e=>(by decide : ¬(((3:V)=0)∨((3:V)=1))) ((FP 3).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (3:V)≠10 by decide,false_or] at hd
    change tally (List.map (assignment H) [0,7,8,9,10,11,12]) = target c 3
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 3 then (1:ℕ) else 0)+((if H.Adj 3 4 then (1:ℕ) else 0)+((if H.Adj 3 5 then (1:ℕ) else 0)+((if H.Adj 3 6 then (1:ℕ) else 0)+((if H.Adj 3 7 then (1:ℕ) else 0)+((if H.Adj 3 8 then (1:ℕ) else 0)+((if H.Adj 3 9 then (1:ℕ) else 0)+(0)))))))=target c 3
    unfold target
    rw [if_congr (H.adj_comm 2 3) rfl rfl]
    by_cases h0 : (3:V)=2∨(3:V)=3 <;>
      by_cases h1 : (3:V)=(BTargets c).1∨(3:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 4 0 then (1:ℕ) else 0)+(if H.Adj 4 1 then (1:ℕ) else 0)+(if H.Adj 4 2 then (1:ℕ) else 0)+(if H.Adj 4 3 then (1:ℕ) else 0)+(if H.Adj 4 4 then (1:ℕ) else 0)+(if H.Adj 4 5 then (1:ℕ) else 0)+(if H.Adj 4 6 then (1:ℕ) else 0)+(if H.Adj 4 7 then (1:ℕ) else 0)+(if H.Adj 4 8 then (1:ℕ) else 0)+(if H.Adj 4 9 then (1:ℕ) else 0)+(if H.Adj 4 10 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 4) rfl rfl,if_congr (F1 4) rfl rfl] at hd
    have q : ¬H.Adj 4 10 := fun e=>(by decide : ¬(((4:V)=0)∨((4:V)=1))) ((FP 4).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (4:V)≠10 by decide,false_or] at hd
    change tally (List.map (assignment H) [1,7,13,14,15,16,17]) = target c 4
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 4 then (1:ℕ) else 0)+((if H.Adj 3 4 then (1:ℕ) else 0)+((if H.Adj 4 5 then (1:ℕ) else 0)+((if H.Adj 4 6 then (1:ℕ) else 0)+((if H.Adj 4 7 then (1:ℕ) else 0)+((if H.Adj 4 8 then (1:ℕ) else 0)+((if H.Adj 4 9 then (1:ℕ) else 0)+(0)))))))=target c 4
    unfold target
    rw [if_congr (H.adj_comm 2 4) rfl rfl]
    rw [if_congr (H.adj_comm 3 4) rfl rfl]
    by_cases h0 : (4:V)=2∨(4:V)=3 <;>
      by_cases h1 : (4:V)=(BTargets c).1∨(4:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 5 0 then (1:ℕ) else 0)+(if H.Adj 5 1 then (1:ℕ) else 0)+(if H.Adj 5 2 then (1:ℕ) else 0)+(if H.Adj 5 3 then (1:ℕ) else 0)+(if H.Adj 5 4 then (1:ℕ) else 0)+(if H.Adj 5 5 then (1:ℕ) else 0)+(if H.Adj 5 6 then (1:ℕ) else 0)+(if H.Adj 5 7 then (1:ℕ) else 0)+(if H.Adj 5 8 then (1:ℕ) else 0)+(if H.Adj 5 9 then (1:ℕ) else 0)+(if H.Adj 5 10 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 5) rfl rfl,if_congr (F1 5) rfl rfl] at hd
    have q : ¬H.Adj 5 10 := fun e=>(by decide : ¬(((5:V)=0)∨((5:V)=1))) ((FP 5).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (5:V)≠10 by decide,false_or] at hd
    change tally (List.map (assignment H) [2,8,13,18,19,20,21]) = target c 5
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 5 then (1:ℕ) else 0)+((if H.Adj 3 5 then (1:ℕ) else 0)+((if H.Adj 4 5 then (1:ℕ) else 0)+((if H.Adj 5 6 then (1:ℕ) else 0)+((if H.Adj 5 7 then (1:ℕ) else 0)+((if H.Adj 5 8 then (1:ℕ) else 0)+((if H.Adj 5 9 then (1:ℕ) else 0)+(0)))))))=target c 5
    unfold target
    rw [if_congr (H.adj_comm 2 5) rfl rfl]
    rw [if_congr (H.adj_comm 3 5) rfl rfl]
    rw [if_congr (H.adj_comm 4 5) rfl rfl]
    by_cases h0 : (5:V)=2∨(5:V)=3 <;>
      by_cases h1 : (5:V)=(BTargets c).1∨(5:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 6 0 then (1:ℕ) else 0)+(if H.Adj 6 1 then (1:ℕ) else 0)+(if H.Adj 6 2 then (1:ℕ) else 0)+(if H.Adj 6 3 then (1:ℕ) else 0)+(if H.Adj 6 4 then (1:ℕ) else 0)+(if H.Adj 6 5 then (1:ℕ) else 0)+(if H.Adj 6 6 then (1:ℕ) else 0)+(if H.Adj 6 7 then (1:ℕ) else 0)+(if H.Adj 6 8 then (1:ℕ) else 0)+(if H.Adj 6 9 then (1:ℕ) else 0)+(if H.Adj 6 10 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 6) rfl rfl,if_congr (F1 6) rfl rfl] at hd
    have q : ¬H.Adj 6 10 := fun e=>(by decide : ¬(((6:V)=0)∨((6:V)=1))) ((FP 6).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (6:V)≠10 by decide,false_or] at hd
    change tally (List.map (assignment H) [3,9,14,18,22,23,24]) = target c 6
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 6 then (1:ℕ) else 0)+((if H.Adj 3 6 then (1:ℕ) else 0)+((if H.Adj 4 6 then (1:ℕ) else 0)+((if H.Adj 5 6 then (1:ℕ) else 0)+((if H.Adj 6 7 then (1:ℕ) else 0)+((if H.Adj 6 8 then (1:ℕ) else 0)+((if H.Adj 6 9 then (1:ℕ) else 0)+(0)))))))=target c 6
    unfold target
    rw [if_congr (H.adj_comm 2 6) rfl rfl]
    rw [if_congr (H.adj_comm 3 6) rfl rfl]
    rw [if_congr (H.adj_comm 4 6) rfl rfl]
    rw [if_congr (H.adj_comm 5 6) rfl rfl]
    by_cases h0 : (6:V)=2∨(6:V)=3 <;>
      by_cases h1 : (6:V)=(BTargets c).1∨(6:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 7 0 then (1:ℕ) else 0)+(if H.Adj 7 1 then (1:ℕ) else 0)+(if H.Adj 7 2 then (1:ℕ) else 0)+(if H.Adj 7 3 then (1:ℕ) else 0)+(if H.Adj 7 4 then (1:ℕ) else 0)+(if H.Adj 7 5 then (1:ℕ) else 0)+(if H.Adj 7 6 then (1:ℕ) else 0)+(if H.Adj 7 7 then (1:ℕ) else 0)+(if H.Adj 7 8 then (1:ℕ) else 0)+(if H.Adj 7 9 then (1:ℕ) else 0)+(if H.Adj 7 10 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 7) rfl rfl,if_congr (F1 7) rfl rfl] at hd
    have q : ¬H.Adj 7 10 := fun e=>(by decide : ¬(((7:V)=0)∨((7:V)=1))) ((FP 7).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (7:V)≠10 by decide,false_or] at hd
    change tally (List.map (assignment H) [4,10,15,19,22,25,26]) = target c 7
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 7 then (1:ℕ) else 0)+((if H.Adj 3 7 then (1:ℕ) else 0)+((if H.Adj 4 7 then (1:ℕ) else 0)+((if H.Adj 5 7 then (1:ℕ) else 0)+((if H.Adj 6 7 then (1:ℕ) else 0)+((if H.Adj 7 8 then (1:ℕ) else 0)+((if H.Adj 7 9 then (1:ℕ) else 0)+(0)))))))=target c 7
    unfold target
    rw [if_congr (H.adj_comm 2 7) rfl rfl]
    rw [if_congr (H.adj_comm 3 7) rfl rfl]
    rw [if_congr (H.adj_comm 4 7) rfl rfl]
    rw [if_congr (H.adj_comm 5 7) rfl rfl]
    rw [if_congr (H.adj_comm 6 7) rfl rfl]
    by_cases h0 : (7:V)=2∨(7:V)=3 <;>
      by_cases h1 : (7:V)=(BTargets c).1∨(7:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 8 0 then (1:ℕ) else 0)+(if H.Adj 8 1 then (1:ℕ) else 0)+(if H.Adj 8 2 then (1:ℕ) else 0)+(if H.Adj 8 3 then (1:ℕ) else 0)+(if H.Adj 8 4 then (1:ℕ) else 0)+(if H.Adj 8 5 then (1:ℕ) else 0)+(if H.Adj 8 6 then (1:ℕ) else 0)+(if H.Adj 8 7 then (1:ℕ) else 0)+(if H.Adj 8 8 then (1:ℕ) else 0)+(if H.Adj 8 9 then (1:ℕ) else 0)+(if H.Adj 8 10 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 8) rfl rfl,if_congr (F1 8) rfl rfl] at hd
    have q : ¬H.Adj 8 10 := fun e=>(by decide : ¬(((8:V)=0)∨((8:V)=1))) ((FP 8).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (8:V)≠10 by decide,false_or] at hd
    change tally (List.map (assignment H) [5,11,16,20,23,25,27]) = target c 8
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 8 then (1:ℕ) else 0)+((if H.Adj 3 8 then (1:ℕ) else 0)+((if H.Adj 4 8 then (1:ℕ) else 0)+((if H.Adj 5 8 then (1:ℕ) else 0)+((if H.Adj 6 8 then (1:ℕ) else 0)+((if H.Adj 7 8 then (1:ℕ) else 0)+((if H.Adj 8 9 then (1:ℕ) else 0)+(0)))))))=target c 8
    unfold target
    rw [if_congr (H.adj_comm 2 8) rfl rfl]
    rw [if_congr (H.adj_comm 3 8) rfl rfl]
    rw [if_congr (H.adj_comm 4 8) rfl rfl]
    rw [if_congr (H.adj_comm 5 8) rfl rfl]
    rw [if_congr (H.adj_comm 6 8) rfl rfl]
    rw [if_congr (H.adj_comm 7 8) rfl rfl]
    by_cases h0 : (8:V)=2∨(8:V)=3 <;>
      by_cases h1 : (8:V)=(BTargets c).1∨(8:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 9 0 then (1:ℕ) else 0)+(if H.Adj 9 1 then (1:ℕ) else 0)+(if H.Adj 9 2 then (1:ℕ) else 0)+(if H.Adj 9 3 then (1:ℕ) else 0)+(if H.Adj 9 4 then (1:ℕ) else 0)+(if H.Adj 9 5 then (1:ℕ) else 0)+(if H.Adj 9 6 then (1:ℕ) else 0)+(if H.Adj 9 7 then (1:ℕ) else 0)+(if H.Adj 9 8 then (1:ℕ) else 0)+(if H.Adj 9 9 then (1:ℕ) else 0)+(if H.Adj 9 10 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 9) rfl rfl,if_congr (F1 9) rfl rfl] at hd
    have q : ¬H.Adj 9 10 := fun e=>(by decide : ¬(((9:V)=0)∨((9:V)=1))) ((FP 9).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (9:V)≠10 by decide,false_or] at hd
    change tally (List.map (assignment H) [6,12,17,21,24,26,27]) = target c 9
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 9 then (1:ℕ) else 0)+((if H.Adj 3 9 then (1:ℕ) else 0)+((if H.Adj 4 9 then (1:ℕ) else 0)+((if H.Adj 5 9 then (1:ℕ) else 0)+((if H.Adj 6 9 then (1:ℕ) else 0)+((if H.Adj 7 9 then (1:ℕ) else 0)+((if H.Adj 8 9 then (1:ℕ) else 0)+(0)))))))=target c 9
    unfold target
    rw [if_congr (H.adj_comm 2 9) rfl rfl]
    rw [if_congr (H.adj_comm 3 9) rfl rfl]
    rw [if_congr (H.adj_comm 4 9) rfl rfl]
    rw [if_congr (H.adj_comm 5 9) rfl rfl]
    rw [if_congr (H.adj_comm 6 9) rfl rfl]
    rw [if_congr (H.adj_comm 7 9) rfl rfl]
    rw [if_congr (H.adj_comm 8 9) rfl rfl]
    by_cases h0 : (9:V)=2∨(9:V)=3 <;>
      by_cases h1 : (9:V)=(BTargets c).1∨(9:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega

end CubicAttachment.ElevenPort
