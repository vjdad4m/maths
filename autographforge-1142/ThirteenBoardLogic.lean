import ThirteenNormalizeSort
import RupLite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Count

namespace CubicAttachment.ThirteenPort.Normalize
open Finset SimpleGraph Std.Sat
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev Atom := Fin 45

def Inner (v : V) : Prop := 2≤v.val ∧ v.val<12
instance (v : V) : Decidable (Inner v) := by unfold Inner; infer_instance

def pair (i : Atom) : V×V := ![(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)] i
def atom (v w : V) : Atom := ![![0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,2,3,4,5,6,7,8,0],![0,0,0,0,9,10,11,12,13,14,15,16,0],![0,0,0,0,0,17,18,19,20,21,22,23,0],![0,0,0,0,0,0,24,25,26,27,28,29,0],![0,0,0,0,0,0,0,30,31,32,33,34,0],![0,0,0,0,0,0,0,0,35,36,37,38,0],![0,0,0,0,0,0,0,0,0,39,40,41,0],![0,0,0,0,0,0,0,0,0,0,42,43,0],![0,0,0,0,0,0,0,0,0,0,0,44,0],![0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0]] v w
def incident : V→List Atom := ![[],[],[0,1,2,3,4,5,6,7,8],[0,9,10,11,12,13,14,15,16],[1,9,17,18,19,20,21,22,23],[2,10,17,24,25,26,27,28,29],[3,11,18,24,30,31,32,33,34],[4,12,19,25,30,35,36,37,38],[5,13,20,26,31,35,39,40,41],[6,14,21,27,32,36,39,42,43],[7,15,22,28,33,37,40,42,44],[8,16,23,29,34,38,41,43,44],[]]

theorem atom_pair : ∀ a b : V,Inner a→Inner b→a.val<b.val→pair (atom a b)=(a,b) := by decide
theorem pair_inside : ∀ i : Atom,Inner (pair i).1 ∧ Inner (pair i).2 ∧ (pair i).1.val<(pair i).2.val := by decide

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

private theorem sumThirteen (f : V→ℕ) :
    (∑ i : V,f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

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
  have F0 (x : V) : H.Adj x 0 ↔ x=12∨x=2∨x=3 := by rw [H.adj_comm,fixed.1]
  have F1 (x : V) : H.Adj x 1 ↔ x=12∨x=(BTargets c).1∨x=(BTargets c).2 := by rw [H.adj_comm,fixed.2]
  have FP (x : V) : H.Adj x 12 ↔ x=0∨x=1 := by rw [H.adj_comm,port]
  have hd := degree v
  have notPort : v≠12 := fun e=> (by rw [e] at vr; exact (by decide : ¬Inner 12) vr)
  rw [D,if_neg notPort,sumThirteen] at hd
  fin_cases v <;> try exact False.elim ((by decide : ¬Inner _) vr)
  · change (if H.Adj 2 0 then (1:ℕ) else 0)+(if H.Adj 2 1 then (1:ℕ) else 0)+(if H.Adj 2 2 then (1:ℕ) else 0)+(if H.Adj 2 3 then (1:ℕ) else 0)+(if H.Adj 2 4 then (1:ℕ) else 0)+(if H.Adj 2 5 then (1:ℕ) else 0)+(if H.Adj 2 6 then (1:ℕ) else 0)+(if H.Adj 2 7 then (1:ℕ) else 0)+(if H.Adj 2 8 then (1:ℕ) else 0)+(if H.Adj 2 9 then (1:ℕ) else 0)+(if H.Adj 2 10 then (1:ℕ) else 0)+(if H.Adj 2 11 then (1:ℕ) else 0)+(if H.Adj 2 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 2) rfl rfl,if_congr (F1 2) rfl rfl] at hd
    have q : ¬H.Adj 2 12 := fun e=>(by decide : ¬(((2:V)=0)∨((2:V)=1))) ((FP 2).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (2:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [0,1,2,3,4,5,6,7,8]) = target c 2
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 3 then (1:ℕ) else 0)+((if H.Adj 2 4 then (1:ℕ) else 0)+((if H.Adj 2 5 then (1:ℕ) else 0)+((if H.Adj 2 6 then (1:ℕ) else 0)+((if H.Adj 2 7 then (1:ℕ) else 0)+((if H.Adj 2 8 then (1:ℕ) else 0)+((if H.Adj 2 9 then (1:ℕ) else 0)+((if H.Adj 2 10 then (1:ℕ) else 0)+((if H.Adj 2 11 then (1:ℕ) else 0)+(0)))))))))=target c 2
    unfold target
    by_cases h0 : (2:V)=2∨(2:V)=3 <;>
      by_cases h1 : (2:V)=(BTargets c).1∨(2:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 3 0 then (1:ℕ) else 0)+(if H.Adj 3 1 then (1:ℕ) else 0)+(if H.Adj 3 2 then (1:ℕ) else 0)+(if H.Adj 3 3 then (1:ℕ) else 0)+(if H.Adj 3 4 then (1:ℕ) else 0)+(if H.Adj 3 5 then (1:ℕ) else 0)+(if H.Adj 3 6 then (1:ℕ) else 0)+(if H.Adj 3 7 then (1:ℕ) else 0)+(if H.Adj 3 8 then (1:ℕ) else 0)+(if H.Adj 3 9 then (1:ℕ) else 0)+(if H.Adj 3 10 then (1:ℕ) else 0)+(if H.Adj 3 11 then (1:ℕ) else 0)+(if H.Adj 3 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 3) rfl rfl,if_congr (F1 3) rfl rfl] at hd
    have q : ¬H.Adj 3 12 := fun e=>(by decide : ¬(((3:V)=0)∨((3:V)=1))) ((FP 3).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (3:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [0,9,10,11,12,13,14,15,16]) = target c 3
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 3 then (1:ℕ) else 0)+((if H.Adj 3 4 then (1:ℕ) else 0)+((if H.Adj 3 5 then (1:ℕ) else 0)+((if H.Adj 3 6 then (1:ℕ) else 0)+((if H.Adj 3 7 then (1:ℕ) else 0)+((if H.Adj 3 8 then (1:ℕ) else 0)+((if H.Adj 3 9 then (1:ℕ) else 0)+((if H.Adj 3 10 then (1:ℕ) else 0)+((if H.Adj 3 11 then (1:ℕ) else 0)+(0)))))))))=target c 3
    unfold target
    rw [if_congr (H.adj_comm 2 3) rfl rfl]
    by_cases h0 : (3:V)=2∨(3:V)=3 <;>
      by_cases h1 : (3:V)=(BTargets c).1∨(3:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 4 0 then (1:ℕ) else 0)+(if H.Adj 4 1 then (1:ℕ) else 0)+(if H.Adj 4 2 then (1:ℕ) else 0)+(if H.Adj 4 3 then (1:ℕ) else 0)+(if H.Adj 4 4 then (1:ℕ) else 0)+(if H.Adj 4 5 then (1:ℕ) else 0)+(if H.Adj 4 6 then (1:ℕ) else 0)+(if H.Adj 4 7 then (1:ℕ) else 0)+(if H.Adj 4 8 then (1:ℕ) else 0)+(if H.Adj 4 9 then (1:ℕ) else 0)+(if H.Adj 4 10 then (1:ℕ) else 0)+(if H.Adj 4 11 then (1:ℕ) else 0)+(if H.Adj 4 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 4) rfl rfl,if_congr (F1 4) rfl rfl] at hd
    have q : ¬H.Adj 4 12 := fun e=>(by decide : ¬(((4:V)=0)∨((4:V)=1))) ((FP 4).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (4:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [1,9,17,18,19,20,21,22,23]) = target c 4
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 4 then (1:ℕ) else 0)+((if H.Adj 3 4 then (1:ℕ) else 0)+((if H.Adj 4 5 then (1:ℕ) else 0)+((if H.Adj 4 6 then (1:ℕ) else 0)+((if H.Adj 4 7 then (1:ℕ) else 0)+((if H.Adj 4 8 then (1:ℕ) else 0)+((if H.Adj 4 9 then (1:ℕ) else 0)+((if H.Adj 4 10 then (1:ℕ) else 0)+((if H.Adj 4 11 then (1:ℕ) else 0)+(0)))))))))=target c 4
    unfold target
    rw [if_congr (H.adj_comm 2 4) rfl rfl]
    rw [if_congr (H.adj_comm 3 4) rfl rfl]
    by_cases h0 : (4:V)=2∨(4:V)=3 <;>
      by_cases h1 : (4:V)=(BTargets c).1∨(4:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 5 0 then (1:ℕ) else 0)+(if H.Adj 5 1 then (1:ℕ) else 0)+(if H.Adj 5 2 then (1:ℕ) else 0)+(if H.Adj 5 3 then (1:ℕ) else 0)+(if H.Adj 5 4 then (1:ℕ) else 0)+(if H.Adj 5 5 then (1:ℕ) else 0)+(if H.Adj 5 6 then (1:ℕ) else 0)+(if H.Adj 5 7 then (1:ℕ) else 0)+(if H.Adj 5 8 then (1:ℕ) else 0)+(if H.Adj 5 9 then (1:ℕ) else 0)+(if H.Adj 5 10 then (1:ℕ) else 0)+(if H.Adj 5 11 then (1:ℕ) else 0)+(if H.Adj 5 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 5) rfl rfl,if_congr (F1 5) rfl rfl] at hd
    have q : ¬H.Adj 5 12 := fun e=>(by decide : ¬(((5:V)=0)∨((5:V)=1))) ((FP 5).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (5:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [2,10,17,24,25,26,27,28,29]) = target c 5
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 5 then (1:ℕ) else 0)+((if H.Adj 3 5 then (1:ℕ) else 0)+((if H.Adj 4 5 then (1:ℕ) else 0)+((if H.Adj 5 6 then (1:ℕ) else 0)+((if H.Adj 5 7 then (1:ℕ) else 0)+((if H.Adj 5 8 then (1:ℕ) else 0)+((if H.Adj 5 9 then (1:ℕ) else 0)+((if H.Adj 5 10 then (1:ℕ) else 0)+((if H.Adj 5 11 then (1:ℕ) else 0)+(0)))))))))=target c 5
    unfold target
    rw [if_congr (H.adj_comm 2 5) rfl rfl]
    rw [if_congr (H.adj_comm 3 5) rfl rfl]
    rw [if_congr (H.adj_comm 4 5) rfl rfl]
    by_cases h0 : (5:V)=2∨(5:V)=3 <;>
      by_cases h1 : (5:V)=(BTargets c).1∨(5:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 6 0 then (1:ℕ) else 0)+(if H.Adj 6 1 then (1:ℕ) else 0)+(if H.Adj 6 2 then (1:ℕ) else 0)+(if H.Adj 6 3 then (1:ℕ) else 0)+(if H.Adj 6 4 then (1:ℕ) else 0)+(if H.Adj 6 5 then (1:ℕ) else 0)+(if H.Adj 6 6 then (1:ℕ) else 0)+(if H.Adj 6 7 then (1:ℕ) else 0)+(if H.Adj 6 8 then (1:ℕ) else 0)+(if H.Adj 6 9 then (1:ℕ) else 0)+(if H.Adj 6 10 then (1:ℕ) else 0)+(if H.Adj 6 11 then (1:ℕ) else 0)+(if H.Adj 6 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 6) rfl rfl,if_congr (F1 6) rfl rfl] at hd
    have q : ¬H.Adj 6 12 := fun e=>(by decide : ¬(((6:V)=0)∨((6:V)=1))) ((FP 6).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (6:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [3,11,18,24,30,31,32,33,34]) = target c 6
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 6 then (1:ℕ) else 0)+((if H.Adj 3 6 then (1:ℕ) else 0)+((if H.Adj 4 6 then (1:ℕ) else 0)+((if H.Adj 5 6 then (1:ℕ) else 0)+((if H.Adj 6 7 then (1:ℕ) else 0)+((if H.Adj 6 8 then (1:ℕ) else 0)+((if H.Adj 6 9 then (1:ℕ) else 0)+((if H.Adj 6 10 then (1:ℕ) else 0)+((if H.Adj 6 11 then (1:ℕ) else 0)+(0)))))))))=target c 6
    unfold target
    rw [if_congr (H.adj_comm 2 6) rfl rfl]
    rw [if_congr (H.adj_comm 3 6) rfl rfl]
    rw [if_congr (H.adj_comm 4 6) rfl rfl]
    rw [if_congr (H.adj_comm 5 6) rfl rfl]
    by_cases h0 : (6:V)=2∨(6:V)=3 <;>
      by_cases h1 : (6:V)=(BTargets c).1∨(6:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 7 0 then (1:ℕ) else 0)+(if H.Adj 7 1 then (1:ℕ) else 0)+(if H.Adj 7 2 then (1:ℕ) else 0)+(if H.Adj 7 3 then (1:ℕ) else 0)+(if H.Adj 7 4 then (1:ℕ) else 0)+(if H.Adj 7 5 then (1:ℕ) else 0)+(if H.Adj 7 6 then (1:ℕ) else 0)+(if H.Adj 7 7 then (1:ℕ) else 0)+(if H.Adj 7 8 then (1:ℕ) else 0)+(if H.Adj 7 9 then (1:ℕ) else 0)+(if H.Adj 7 10 then (1:ℕ) else 0)+(if H.Adj 7 11 then (1:ℕ) else 0)+(if H.Adj 7 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 7) rfl rfl,if_congr (F1 7) rfl rfl] at hd
    have q : ¬H.Adj 7 12 := fun e=>(by decide : ¬(((7:V)=0)∨((7:V)=1))) ((FP 7).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (7:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [4,12,19,25,30,35,36,37,38]) = target c 7
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 7 then (1:ℕ) else 0)+((if H.Adj 3 7 then (1:ℕ) else 0)+((if H.Adj 4 7 then (1:ℕ) else 0)+((if H.Adj 5 7 then (1:ℕ) else 0)+((if H.Adj 6 7 then (1:ℕ) else 0)+((if H.Adj 7 8 then (1:ℕ) else 0)+((if H.Adj 7 9 then (1:ℕ) else 0)+((if H.Adj 7 10 then (1:ℕ) else 0)+((if H.Adj 7 11 then (1:ℕ) else 0)+(0)))))))))=target c 7
    unfold target
    rw [if_congr (H.adj_comm 2 7) rfl rfl]
    rw [if_congr (H.adj_comm 3 7) rfl rfl]
    rw [if_congr (H.adj_comm 4 7) rfl rfl]
    rw [if_congr (H.adj_comm 5 7) rfl rfl]
    rw [if_congr (H.adj_comm 6 7) rfl rfl]
    by_cases h0 : (7:V)=2∨(7:V)=3 <;>
      by_cases h1 : (7:V)=(BTargets c).1∨(7:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 8 0 then (1:ℕ) else 0)+(if H.Adj 8 1 then (1:ℕ) else 0)+(if H.Adj 8 2 then (1:ℕ) else 0)+(if H.Adj 8 3 then (1:ℕ) else 0)+(if H.Adj 8 4 then (1:ℕ) else 0)+(if H.Adj 8 5 then (1:ℕ) else 0)+(if H.Adj 8 6 then (1:ℕ) else 0)+(if H.Adj 8 7 then (1:ℕ) else 0)+(if H.Adj 8 8 then (1:ℕ) else 0)+(if H.Adj 8 9 then (1:ℕ) else 0)+(if H.Adj 8 10 then (1:ℕ) else 0)+(if H.Adj 8 11 then (1:ℕ) else 0)+(if H.Adj 8 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 8) rfl rfl,if_congr (F1 8) rfl rfl] at hd
    have q : ¬H.Adj 8 12 := fun e=>(by decide : ¬(((8:V)=0)∨((8:V)=1))) ((FP 8).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (8:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [5,13,20,26,31,35,39,40,41]) = target c 8
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 8 then (1:ℕ) else 0)+((if H.Adj 3 8 then (1:ℕ) else 0)+((if H.Adj 4 8 then (1:ℕ) else 0)+((if H.Adj 5 8 then (1:ℕ) else 0)+((if H.Adj 6 8 then (1:ℕ) else 0)+((if H.Adj 7 8 then (1:ℕ) else 0)+((if H.Adj 8 9 then (1:ℕ) else 0)+((if H.Adj 8 10 then (1:ℕ) else 0)+((if H.Adj 8 11 then (1:ℕ) else 0)+(0)))))))))=target c 8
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
  · change (if H.Adj 9 0 then (1:ℕ) else 0)+(if H.Adj 9 1 then (1:ℕ) else 0)+(if H.Adj 9 2 then (1:ℕ) else 0)+(if H.Adj 9 3 then (1:ℕ) else 0)+(if H.Adj 9 4 then (1:ℕ) else 0)+(if H.Adj 9 5 then (1:ℕ) else 0)+(if H.Adj 9 6 then (1:ℕ) else 0)+(if H.Adj 9 7 then (1:ℕ) else 0)+(if H.Adj 9 8 then (1:ℕ) else 0)+(if H.Adj 9 9 then (1:ℕ) else 0)+(if H.Adj 9 10 then (1:ℕ) else 0)+(if H.Adj 9 11 then (1:ℕ) else 0)+(if H.Adj 9 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 9) rfl rfl,if_congr (F1 9) rfl rfl] at hd
    have q : ¬H.Adj 9 12 := fun e=>(by decide : ¬(((9:V)=0)∨((9:V)=1))) ((FP 9).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (9:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [6,14,21,27,32,36,39,42,43]) = target c 9
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 9 then (1:ℕ) else 0)+((if H.Adj 3 9 then (1:ℕ) else 0)+((if H.Adj 4 9 then (1:ℕ) else 0)+((if H.Adj 5 9 then (1:ℕ) else 0)+((if H.Adj 6 9 then (1:ℕ) else 0)+((if H.Adj 7 9 then (1:ℕ) else 0)+((if H.Adj 8 9 then (1:ℕ) else 0)+((if H.Adj 9 10 then (1:ℕ) else 0)+((if H.Adj 9 11 then (1:ℕ) else 0)+(0)))))))))=target c 9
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
  · change (if H.Adj 10 0 then (1:ℕ) else 0)+(if H.Adj 10 1 then (1:ℕ) else 0)+(if H.Adj 10 2 then (1:ℕ) else 0)+(if H.Adj 10 3 then (1:ℕ) else 0)+(if H.Adj 10 4 then (1:ℕ) else 0)+(if H.Adj 10 5 then (1:ℕ) else 0)+(if H.Adj 10 6 then (1:ℕ) else 0)+(if H.Adj 10 7 then (1:ℕ) else 0)+(if H.Adj 10 8 then (1:ℕ) else 0)+(if H.Adj 10 9 then (1:ℕ) else 0)+(if H.Adj 10 10 then (1:ℕ) else 0)+(if H.Adj 10 11 then (1:ℕ) else 0)+(if H.Adj 10 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 10) rfl rfl,if_congr (F1 10) rfl rfl] at hd
    have q : ¬H.Adj 10 12 := fun e=>(by decide : ¬(((10:V)=0)∨((10:V)=1))) ((FP 10).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (10:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [7,15,22,28,33,37,40,42,44]) = target c 10
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 10 then (1:ℕ) else 0)+((if H.Adj 3 10 then (1:ℕ) else 0)+((if H.Adj 4 10 then (1:ℕ) else 0)+((if H.Adj 5 10 then (1:ℕ) else 0)+((if H.Adj 6 10 then (1:ℕ) else 0)+((if H.Adj 7 10 then (1:ℕ) else 0)+((if H.Adj 8 10 then (1:ℕ) else 0)+((if H.Adj 9 10 then (1:ℕ) else 0)+((if H.Adj 10 11 then (1:ℕ) else 0)+(0)))))))))=target c 10
    unfold target
    rw [if_congr (H.adj_comm 2 10) rfl rfl]
    rw [if_congr (H.adj_comm 3 10) rfl rfl]
    rw [if_congr (H.adj_comm 4 10) rfl rfl]
    rw [if_congr (H.adj_comm 5 10) rfl rfl]
    rw [if_congr (H.adj_comm 6 10) rfl rfl]
    rw [if_congr (H.adj_comm 7 10) rfl rfl]
    rw [if_congr (H.adj_comm 8 10) rfl rfl]
    rw [if_congr (H.adj_comm 9 10) rfl rfl]
    by_cases h0 : (10:V)=2∨(10:V)=3 <;>
      by_cases h1 : (10:V)=(BTargets c).1∨(10:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega
  · change (if H.Adj 11 0 then (1:ℕ) else 0)+(if H.Adj 11 1 then (1:ℕ) else 0)+(if H.Adj 11 2 then (1:ℕ) else 0)+(if H.Adj 11 3 then (1:ℕ) else 0)+(if H.Adj 11 4 then (1:ℕ) else 0)+(if H.Adj 11 5 then (1:ℕ) else 0)+(if H.Adj 11 6 then (1:ℕ) else 0)+(if H.Adj 11 7 then (1:ℕ) else 0)+(if H.Adj 11 8 then (1:ℕ) else 0)+(if H.Adj 11 9 then (1:ℕ) else 0)+(if H.Adj 11 10 then (1:ℕ) else 0)+(if H.Adj 11 11 then (1:ℕ) else 0)+(if H.Adj 11 12 then (1:ℕ) else 0)=3 at hd
    rw [if_congr (F0 11) rfl rfl,if_congr (F1 11) rfl rfl] at hd
    have q : ¬H.Adj 11 12 := fun e=>(by decide : ¬(((11:V)=0)∨((11:V)=1))) ((FP 11).mp e)
    simp only [q,if_false,add_zero,H.loopless.irrefl,show (11:V)≠12 by decide,false_or] at hd
    change tally (List.map (assignment H) [8,16,23,29,34,38,41,43,44]) = target c 11
    simp only [List.map_cons,List.map_nil,tally,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (if H.Adj 2 11 then (1:ℕ) else 0)+((if H.Adj 3 11 then (1:ℕ) else 0)+((if H.Adj 4 11 then (1:ℕ) else 0)+((if H.Adj 5 11 then (1:ℕ) else 0)+((if H.Adj 6 11 then (1:ℕ) else 0)+((if H.Adj 7 11 then (1:ℕ) else 0)+((if H.Adj 8 11 then (1:ℕ) else 0)+((if H.Adj 9 11 then (1:ℕ) else 0)+((if H.Adj 10 11 then (1:ℕ) else 0)+(0)))))))))=target c 11
    unfold target
    rw [if_congr (H.adj_comm 2 11) rfl rfl]
    rw [if_congr (H.adj_comm 3 11) rfl rfl]
    rw [if_congr (H.adj_comm 4 11) rfl rfl]
    rw [if_congr (H.adj_comm 5 11) rfl rfl]
    rw [if_congr (H.adj_comm 6 11) rfl rfl]
    rw [if_congr (H.adj_comm 7 11) rfl rfl]
    rw [if_congr (H.adj_comm 8 11) rfl rfl]
    rw [if_congr (H.adj_comm 9 11) rfl rfl]
    rw [if_congr (H.adj_comm 10 11) rfl rfl]
    by_cases h0 : (11:V)=2∨(11:V)=3 <;>
      by_cases h1 : (11:V)=(BTargets c).1∨(11:V)=(BTargets c).2 <;>
      simp only [h0,h1,if_true,if_false] at hd ⊢ <;> omega

end CubicAttachment.ThirteenPort.Normalize
