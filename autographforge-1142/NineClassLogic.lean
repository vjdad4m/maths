import NinePortGraphs
import RupLite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases

namespace CubicAttachment.NinePort
open Finset SimpleGraph Std.Sat
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev Atom := Fin 27
def e (i : Atom) : V×V := (![(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(1, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 5),(2, 6),(2, 7),(3, 4),(3, 5),(3, 6),(3, 7),(4, 5),(4, 6),(4, 7),(5, 6),(5, 7),(6, 7)]) i
def incident : V→List Atom := ![[0,1,2,3,4,5],[6,7,8,9,10,11],[0,6,12,13,14,15,16],[1,7,12,17,18,19,20],[2,8,13,17,21,22,23],[3,9,14,18,21,24,25],[4,10,15,19,22,24,26],[5,11,16,20,23,25,26],[]]
def target (i : V) : Nat := if i=0 ∨ i=1 then 2 else 3

def assignment (H : SimpleGraph V) [DecidableRel H.Adj] (i : Atom) : Bool :=
  decide (H.Adj (e i).1 (e i).2)

def PortAnchored (H : SimpleGraph V) : Prop :=
  ∀ i,H.Adj 8 i ↔ i=0∨i=1

def DegreeAnchored (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∀ i,H.degree i=if i=8 then 2 else 3

def bump (b : Bool) : ℕ := if b then 1 else 0
def summ (b : List Bool) : Nat := b.foldr (fun z k=>bump z+k) 0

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

private theorem sumNine (f : Fin 9→ℕ) :
    (∑ i : Fin 9,f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8 := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_eight]
  rfl

theorem tally (H : SimpleGraph V) [DecidableRel H.Adj] (port : PortAnchored H)
    (degree : DegreeAnchored H) (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    {v : V} (notPort : v≠8) : summ ((incident v).map (assignment H))=target v := by
  have E : H.degree v = ∑ i : V,if H.Adj v i then 1 else 0 := by
    rw [←card_neighborFinset_eq_degree,card_eq_sum_ones,←sum_filter]
    congr 1
    ext x; simp [mem_neighborFinset]
  have zeroone : ¬ H.Adj 0 1 := tri 8 0 1 ((port 0).mpr (Or.inl rfl)) ((port 1).mpr (Or.inr rfl))
  have onezero := mt (fun h : H.Adj 1 0=>h.symm) zeroone
  have portRight : ∀ a : V,H.Adj a 8 ↔ a=0∨a=1 :=
    fun a=>⟨fun h=>(port a).mp h.symm,fun h=>((port a).mpr h).symm⟩
  have HD := degree v
  rw [E,if_neg notPort] at HD
  fin_cases v <;> first | exact (notPort rfl).elim | skip
  · change (∑ i : Fin 9,if H.Adj 0 i then (1:ℕ) else 0)=3 at HD
    rw [sumNine] at HD
    change ((if H.Adj 0 0 then (1:ℕ) else 0)+(if H.Adj 0 1 then (1:ℕ) else 0)+(if H.Adj 0 2 then (1:ℕ) else 0)+(if H.Adj 0 3 then (1:ℕ) else 0)+(if H.Adj 0 4 then (1:ℕ) else 0)+(if H.Adj 0 5 then (1:ℕ) else 0)+(if H.Adj 0 6 then (1:ℕ) else 0)+(if H.Adj 0 7 then (1:ℕ) else 0)+(if H.Adj 0 8 then (1:ℕ) else 0))=3 at HD
    change summ [assignment H 0,assignment H 1,assignment H 2,assignment H 3,assignment H 4,assignment H 5]=target (0:V)
    simp only [summ,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change (((if H.Adj 0 2 then (1:ℕ) else 0)+((if H.Adj 0 3 then (1:ℕ) else 0)+((if H.Adj 0 4 then (1:ℕ) else 0)+((if H.Adj 0 5 then (1:ℕ) else 0)+((if H.Adj 0 6 then (1:ℕ) else 0)+((if H.Adj 0 7 then (1:ℕ) else 0)+0)))))))=2
    simp only [show ¬ H.Adj 0 0 from H.loopless.irrefl _,show H.Adj 0 8 from (portRight 0).mpr (Or.inl rfl),zeroone,onezero,if_false,if_true] at HD
    omega
  · change (∑ i : Fin 9,if H.Adj 1 i then (1:ℕ) else 0)=3 at HD
    rw [sumNine] at HD
    change ((if H.Adj 1 0 then (1:ℕ) else 0)+(if H.Adj 1 1 then (1:ℕ) else 0)+(if H.Adj 1 2 then (1:ℕ) else 0)+(if H.Adj 1 3 then (1:ℕ) else 0)+(if H.Adj 1 4 then (1:ℕ) else 0)+(if H.Adj 1 5 then (1:ℕ) else 0)+(if H.Adj 1 6 then (1:ℕ) else 0)+(if H.Adj 1 7 then (1:ℕ) else 0)+(if H.Adj 1 8 then (1:ℕ) else 0))=3 at HD
    change summ [assignment H 6,assignment H 7,assignment H 8,assignment H 9,assignment H 10,assignment H 11]=target (1:V)
    simp only [summ,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change ((if H.Adj 1 2 then (1:ℕ) else 0)+((if H.Adj 1 3 then (1:ℕ) else 0)+((if H.Adj 1 4 then (1:ℕ) else 0)+((if H.Adj 1 5 then (1:ℕ) else 0)+((if H.Adj 1 6 then (1:ℕ) else 0)+((if H.Adj 1 7 then (1:ℕ) else 0)+0))))))=2
    change ((if H.Adj 1 2 then (1:ℕ) else 0)+((if H.Adj 1 3 then (1:ℕ) else 0)+((if H.Adj 1 4 then (1:ℕ) else 0)+((if H.Adj 1 5 then (1:ℕ) else 0)+((if H.Adj 1 6 then (1:ℕ) else 0)+((if H.Adj 1 7 then (1:ℕ) else 0)+0))))))=2
    simp only [show ¬ H.Adj 1 1 from H.loopless.irrefl _,show H.Adj 1 8 from (portRight 1).mpr (Or.inr rfl),zeroone,onezero,if_false,if_true] at HD
    omega
  · change (∑ i : Fin 9,if H.Adj 2 i then (1:ℕ) else 0)=3 at HD
    rw [sumNine] at HD
    change ((if H.Adj 2 0 then (1:ℕ) else 0)+(if H.Adj 2 1 then (1:ℕ) else 0)+(if H.Adj 2 2 then (1:ℕ) else 0)+(if H.Adj 2 3 then (1:ℕ) else 0)+(if H.Adj 2 4 then (1:ℕ) else 0)+(if H.Adj 2 5 then (1:ℕ) else 0)+(if H.Adj 2 6 then (1:ℕ) else 0)+(if H.Adj 2 7 then (1:ℕ) else 0)+(if H.Adj 2 8 then (1:ℕ) else 0))=3 at HD
    change summ [assignment H 0,assignment H 6,assignment H 12,assignment H 13,assignment H 14,assignment H 15,assignment H 16]=target (2:V)
    simp only [summ,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change ((if H.Adj 0 2 then (1:ℕ) else 0)+((if H.Adj 1 2 then (1:ℕ) else 0)+((if H.Adj 2 3 then (1:ℕ) else 0)+((if H.Adj 2 4 then (1:ℕ) else 0)+((if H.Adj 2 5 then (1:ℕ) else 0)+((if H.Adj 2 6 then (1:ℕ) else 0)+((if H.Adj 2 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show H.Adj 0 2 ↔ H.Adj 2 0 from H.adj_comm _ _,show H.Adj 1 2 ↔ H.Adj 2 1 from H.adj_comm _ _]
    change ((if H.Adj 2 0 then (1:ℕ) else 0)+((if H.Adj 2 1 then (1:ℕ) else 0)+((if H.Adj 2 3 then (1:ℕ) else 0)+((if H.Adj 2 4 then (1:ℕ) else 0)+((if H.Adj 2 5 then (1:ℕ) else 0)+((if H.Adj 2 6 then (1:ℕ) else 0)+((if H.Adj 2 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show ¬ H.Adj 2 2 from H.loopless.irrefl _,show ¬ H.Adj 2 8 from fun h=>(((portRight 2).mp h).elim (by decide : (2:V)≠0) (by decide : (2:V)≠1)),zeroone,onezero,if_false,if_true] at HD
    omega
  · change (∑ i : Fin 9,if H.Adj 3 i then (1:ℕ) else 0)=3 at HD
    rw [sumNine] at HD
    change ((if H.Adj 3 0 then (1:ℕ) else 0)+(if H.Adj 3 1 then (1:ℕ) else 0)+(if H.Adj 3 2 then (1:ℕ) else 0)+(if H.Adj 3 3 then (1:ℕ) else 0)+(if H.Adj 3 4 then (1:ℕ) else 0)+(if H.Adj 3 5 then (1:ℕ) else 0)+(if H.Adj 3 6 then (1:ℕ) else 0)+(if H.Adj 3 7 then (1:ℕ) else 0)+(if H.Adj 3 8 then (1:ℕ) else 0))=3 at HD
    change summ [assignment H 1,assignment H 7,assignment H 12,assignment H 17,assignment H 18,assignment H 19,assignment H 20]=target (3:V)
    simp only [summ,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change ((if H.Adj 0 3 then (1:ℕ) else 0)+((if H.Adj 1 3 then (1:ℕ) else 0)+((if H.Adj 2 3 then (1:ℕ) else 0)+((if H.Adj 3 4 then (1:ℕ) else 0)+((if H.Adj 3 5 then (1:ℕ) else 0)+((if H.Adj 3 6 then (1:ℕ) else 0)+((if H.Adj 3 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show H.Adj 0 3 ↔ H.Adj 3 0 from H.adj_comm _ _,show H.Adj 1 3 ↔ H.Adj 3 1 from H.adj_comm _ _,show H.Adj 2 3 ↔ H.Adj 3 2 from H.adj_comm _ _]
    change ((if H.Adj 3 0 then (1:ℕ) else 0)+((if H.Adj 3 1 then (1:ℕ) else 0)+((if H.Adj 3 2 then (1:ℕ) else 0)+((if H.Adj 3 4 then (1:ℕ) else 0)+((if H.Adj 3 5 then (1:ℕ) else 0)+((if H.Adj 3 6 then (1:ℕ) else 0)+((if H.Adj 3 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show ¬ H.Adj 3 3 from H.loopless.irrefl _,show ¬ H.Adj 3 8 from fun h=>(((portRight 3).mp h).elim (by decide : (3:V)≠0) (by decide : (3:V)≠1)),zeroone,onezero,if_false,if_true] at HD
    omega
  · change (∑ i : Fin 9,if H.Adj 4 i then (1:ℕ) else 0)=3 at HD
    rw [sumNine] at HD
    change ((if H.Adj 4 0 then (1:ℕ) else 0)+(if H.Adj 4 1 then (1:ℕ) else 0)+(if H.Adj 4 2 then (1:ℕ) else 0)+(if H.Adj 4 3 then (1:ℕ) else 0)+(if H.Adj 4 4 then (1:ℕ) else 0)+(if H.Adj 4 5 then (1:ℕ) else 0)+(if H.Adj 4 6 then (1:ℕ) else 0)+(if H.Adj 4 7 then (1:ℕ) else 0)+(if H.Adj 4 8 then (1:ℕ) else 0))=3 at HD
    change summ [assignment H 2,assignment H 8,assignment H 13,assignment H 17,assignment H 21,assignment H 22,assignment H 23]=target (4:V)
    simp only [summ,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change ((if H.Adj 0 4 then (1:ℕ) else 0)+((if H.Adj 1 4 then (1:ℕ) else 0)+((if H.Adj 2 4 then (1:ℕ) else 0)+((if H.Adj 3 4 then (1:ℕ) else 0)+((if H.Adj 4 5 then (1:ℕ) else 0)+((if H.Adj 4 6 then (1:ℕ) else 0)+((if H.Adj 4 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show H.Adj 0 4 ↔ H.Adj 4 0 from H.adj_comm _ _,show H.Adj 1 4 ↔ H.Adj 4 1 from H.adj_comm _ _,show H.Adj 2 4 ↔ H.Adj 4 2 from H.adj_comm _ _,show H.Adj 3 4 ↔ H.Adj 4 3 from H.adj_comm _ _]
    change ((if H.Adj 4 0 then (1:ℕ) else 0)+((if H.Adj 4 1 then (1:ℕ) else 0)+((if H.Adj 4 2 then (1:ℕ) else 0)+((if H.Adj 4 3 then (1:ℕ) else 0)+((if H.Adj 4 5 then (1:ℕ) else 0)+((if H.Adj 4 6 then (1:ℕ) else 0)+((if H.Adj 4 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show ¬ H.Adj 4 4 from H.loopless.irrefl _,show ¬ H.Adj 4 8 from fun h=>(((portRight 4).mp h).elim (by decide : (4:V)≠0) (by decide : (4:V)≠1)),zeroone,onezero,if_false,if_true] at HD
    omega
  · change (∑ i : Fin 9,if H.Adj 5 i then (1:ℕ) else 0)=3 at HD
    rw [sumNine] at HD
    change ((if H.Adj 5 0 then (1:ℕ) else 0)+(if H.Adj 5 1 then (1:ℕ) else 0)+(if H.Adj 5 2 then (1:ℕ) else 0)+(if H.Adj 5 3 then (1:ℕ) else 0)+(if H.Adj 5 4 then (1:ℕ) else 0)+(if H.Adj 5 5 then (1:ℕ) else 0)+(if H.Adj 5 6 then (1:ℕ) else 0)+(if H.Adj 5 7 then (1:ℕ) else 0)+(if H.Adj 5 8 then (1:ℕ) else 0))=3 at HD
    change summ [assignment H 3,assignment H 9,assignment H 14,assignment H 18,assignment H 21,assignment H 24,assignment H 25]=target (5:V)
    simp only [summ,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change ((if H.Adj 0 5 then (1:ℕ) else 0)+((if H.Adj 1 5 then (1:ℕ) else 0)+((if H.Adj 2 5 then (1:ℕ) else 0)+((if H.Adj 3 5 then (1:ℕ) else 0)+((if H.Adj 4 5 then (1:ℕ) else 0)+((if H.Adj 5 6 then (1:ℕ) else 0)+((if H.Adj 5 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show H.Adj 0 5 ↔ H.Adj 5 0 from H.adj_comm _ _,show H.Adj 1 5 ↔ H.Adj 5 1 from H.adj_comm _ _,show H.Adj 2 5 ↔ H.Adj 5 2 from H.adj_comm _ _,show H.Adj 3 5 ↔ H.Adj 5 3 from H.adj_comm _ _,show H.Adj 4 5 ↔ H.Adj 5 4 from H.adj_comm _ _]
    change ((if H.Adj 5 0 then (1:ℕ) else 0)+((if H.Adj 5 1 then (1:ℕ) else 0)+((if H.Adj 5 2 then (1:ℕ) else 0)+((if H.Adj 5 3 then (1:ℕ) else 0)+((if H.Adj 5 4 then (1:ℕ) else 0)+((if H.Adj 5 6 then (1:ℕ) else 0)+((if H.Adj 5 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show ¬ H.Adj 5 5 from H.loopless.irrefl _,show ¬ H.Adj 5 8 from fun h=>(((portRight 5).mp h).elim (by decide : (5:V)≠0) (by decide : (5:V)≠1)),zeroone,onezero,if_false,if_true] at HD
    omega
  · change (∑ i : Fin 9,if H.Adj 6 i then (1:ℕ) else 0)=3 at HD
    rw [sumNine] at HD
    change ((if H.Adj 6 0 then (1:ℕ) else 0)+(if H.Adj 6 1 then (1:ℕ) else 0)+(if H.Adj 6 2 then (1:ℕ) else 0)+(if H.Adj 6 3 then (1:ℕ) else 0)+(if H.Adj 6 4 then (1:ℕ) else 0)+(if H.Adj 6 5 then (1:ℕ) else 0)+(if H.Adj 6 6 then (1:ℕ) else 0)+(if H.Adj 6 7 then (1:ℕ) else 0)+(if H.Adj 6 8 then (1:ℕ) else 0))=3 at HD
    change summ [assignment H 4,assignment H 10,assignment H 15,assignment H 19,assignment H 22,assignment H 24,assignment H 26]=target (6:V)
    simp only [summ,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change ((if H.Adj 0 6 then (1:ℕ) else 0)+((if H.Adj 1 6 then (1:ℕ) else 0)+((if H.Adj 2 6 then (1:ℕ) else 0)+((if H.Adj 3 6 then (1:ℕ) else 0)+((if H.Adj 4 6 then (1:ℕ) else 0)+((if H.Adj 5 6 then (1:ℕ) else 0)+((if H.Adj 6 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show H.Adj 0 6 ↔ H.Adj 6 0 from H.adj_comm _ _,show H.Adj 1 6 ↔ H.Adj 6 1 from H.adj_comm _ _,show H.Adj 2 6 ↔ H.Adj 6 2 from H.adj_comm _ _,show H.Adj 3 6 ↔ H.Adj 6 3 from H.adj_comm _ _,show H.Adj 4 6 ↔ H.Adj 6 4 from H.adj_comm _ _,show H.Adj 5 6 ↔ H.Adj 6 5 from H.adj_comm _ _]
    change ((if H.Adj 6 0 then (1:ℕ) else 0)+((if H.Adj 6 1 then (1:ℕ) else 0)+((if H.Adj 6 2 then (1:ℕ) else 0)+((if H.Adj 6 3 then (1:ℕ) else 0)+((if H.Adj 6 4 then (1:ℕ) else 0)+((if H.Adj 6 5 then (1:ℕ) else 0)+((if H.Adj 6 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show ¬ H.Adj 6 6 from H.loopless.irrefl _,show ¬ H.Adj 6 8 from fun h=>(((portRight 6).mp h).elim (by decide : (6:V)≠0) (by decide : (6:V)≠1)),zeroone,onezero,if_false,if_true] at HD
    omega
  · change (∑ i : Fin 9,if H.Adj 7 i then (1:ℕ) else 0)=3 at HD
    rw [sumNine] at HD
    change ((if H.Adj 7 0 then (1:ℕ) else 0)+(if H.Adj 7 1 then (1:ℕ) else 0)+(if H.Adj 7 2 then (1:ℕ) else 0)+(if H.Adj 7 3 then (1:ℕ) else 0)+(if H.Adj 7 4 then (1:ℕ) else 0)+(if H.Adj 7 5 then (1:ℕ) else 0)+(if H.Adj 7 6 then (1:ℕ) else 0)+(if H.Adj 7 7 then (1:ℕ) else 0)+(if H.Adj 7 8 then (1:ℕ) else 0))=3 at HD
    change summ [assignment H 5,assignment H 11,assignment H 16,assignment H 20,assignment H 23,assignment H 25,assignment H 26]=target (7:V)
    simp only [summ,List.foldr_cons,List.foldr_nil,assignment,bump_decide]
    change ((if H.Adj 0 7 then (1:ℕ) else 0)+((if H.Adj 1 7 then (1:ℕ) else 0)+((if H.Adj 2 7 then (1:ℕ) else 0)+((if H.Adj 3 7 then (1:ℕ) else 0)+((if H.Adj 4 7 then (1:ℕ) else 0)+((if H.Adj 5 7 then (1:ℕ) else 0)+((if H.Adj 6 7 then (1:ℕ) else 0)+0)))))))=3
    simp only [show H.Adj 0 7 ↔ H.Adj 7 0 from H.adj_comm _ _,show H.Adj 1 7 ↔ H.Adj 7 1 from H.adj_comm _ _,show H.Adj 2 7 ↔ H.Adj 7 2 from H.adj_comm _ _,show H.Adj 3 7 ↔ H.Adj 7 3 from H.adj_comm _ _,show H.Adj 4 7 ↔ H.Adj 7 4 from H.adj_comm _ _,show H.Adj 5 7 ↔ H.Adj 7 5 from H.adj_comm _ _,show H.Adj 6 7 ↔ H.Adj 7 6 from H.adj_comm _ _]
    change ((if H.Adj 7 0 then (1:ℕ) else 0)+((if H.Adj 7 1 then (1:ℕ) else 0)+((if H.Adj 7 2 then (1:ℕ) else 0)+((if H.Adj 7 3 then (1:ℕ) else 0)+((if H.Adj 7 4 then (1:ℕ) else 0)+((if H.Adj 7 5 then (1:ℕ) else 0)+((if H.Adj 7 6 then (1:ℕ) else 0)+0)))))))=3
    simp only [show ¬ H.Adj 7 7 from H.loopless.irrefl _,show ¬ H.Adj 7 8 from fun h=>(((portRight 7).mp h).elim (by decide : (7:V)≠0) (by decide : (7:V)≠1)),zeroone,onezero,if_false,if_true] at HD
    omega
#print axioms tally
end CubicAttachment.NinePort
