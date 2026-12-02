import TenPortSort
import RupLite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Count

/-! The 28 Boolean variables are the edges between the eight non-port vertices. -/
namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph Std.Sat
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev Atom := Fin 28

def pair : Atom→V×V := ![(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(0, 6),(0, 7),(1, 2),(1, 3),(1, 4),(1, 5),(1, 6),(1, 7),(2, 3),(2, 4),(2, 5),(2, 6),(2, 7),(3, 4),(3, 5),(3, 6),(3, 7),(4, 5),(4, 6),(4, 7),(5, 6),(5, 7),(6, 7)]
def atom (a b : V) : Atom := ![![0,0,1,2,3,4,5,6,0,0],![0,0,7,8,9,10,11,12,0,0],![1,7,0,13,14,15,16,17,0,0],![2,8,13,0,18,19,20,21,0,0],![3,9,14,18,0,22,23,24,0,0],![4,10,15,19,22,0,25,26,0,0],![5,11,16,20,23,25,0,27,0,0],![6,12,17,21,24,26,27,0,0,0],![0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0]] a b

def incident : V→List Atom := ![[0,1,2,3,4,5,6],[0,7,8,9,10,11,12],[1,7,13,14,15,16,17],[2,8,13,18,19,20,21],[3,9,14,18,22,23,24],[4,10,15,19,22,25,26],[5,11,16,20,23,25,27],[6,12,17,21,24,26,27],[],[]]
def Inner (a : V) : Prop := a.val<8
instance (a : V) : Decidable (Inner a) := by unfold Inner; infer_instance

theorem atom_pair : ∀ a b : V,Inner a→Inner b→a.val<b.val→pair (atom a b)=(a,b) := by decide
theorem pair_inside : ∀ i : Atom,Inner (pair i).1 ∧ Inner (pair i).2 ∧ (pair i).1.val<(pair i).2.val := by decide

def assignment (H : SimpleGraph V) [DecidableRel H.Adj] (i : Atom) : Bool := decide (H.Adj (pair i).1 (pair i).2)
def flags (H : SimpleGraph V) [DecidableRel H.Adj] : List Bool :=
  (List.finRange 28).map (assignment H)
def bits (n w : ℕ) : List Bool := (List.range n).map (fun i=>w.testBit i)
def wordFlags (w : ℕ) : List Bool := (List.finRange 28).map (fun i=> w.testBit i.val)
def keyAtoms (m : Profile) (a : V) : List Atom := (major m).map (fun i=>atom i a)
def inPort (m : Profile) (p : Fin 2) (a : V) : Prop :=
  a=(if p=0 then targets8 m else targets9 m).1 ∨
  a=(if p=0 then targets8 m else targets9 m).2
instance (m : Profile) (p : Fin 2) (a : V) : Decidable (inPort m p a) := by unfold inPort; infer_instance

def target (m : Profile) (a : V) : ℕ :=
  3-(if inPort m 0 a then 1 else 0)-(if inPort m 1 a then 1 else 0)

def bump (b : Bool) : ℕ := if b then 1 else 0

def tally (b : List Bool) : ℕ := b.foldr (fun z k=>bump z+k) 0

private theorem bump_decide (P : Prop) [Decidable P] :
    bump (decide P)=(if P then 1 else 0) := by
  by_cases h : P <;> simp [bump,h]

theorem tally_countP (es : List Atom) (a : Atom→Bool) :
    tally (es.map a) = es.countP a := by
  induction es with
  | nil => rfl
  | cons i is ih =>
    change bump (a i)+tally (is.map a)=(i::is).countP a
    rw [ih]
    cases h : a i <;> simp [bump,h,Nat.add_comm]

private theorem sumTen (f : V→ℕ) :
    (∑ i : V,f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

private theorem degree_sum (H : SimpleGraph V) [DecidableRel H.Adj] (a : V) :
    H.degree a = ∑ i : V,if H.Adj a i then 1 else 0 := by
  rw [←card_neighborFinset_eq_degree,card_eq_sum_ones,←sum_filter]
  congr 1
  ext y
  simp only [H.mem_neighborFinset,mem_filter,mem_univ,true_and]

private theorem keyAtom_correct (m : Profile) : ∀ x a : V,
    x∈major m→Free m a→Inner x∧Inner a∧x.val<a.val := by fin_cases m <;> decide

theorem key_of_assignment (H : SimpleGraph V) [DecidableRel H.Adj] (m : Profile) {a : V} (fr : Free m a) :
    bitsKey ((keyAtoms m a).map (assignment H))=key H m a := by
  unfold keyAtoms key
  rw [List.map_map]
  apply congrArg bitsKey
  apply List.map_congr_left
  intro b hb
  have P := keyAtom_correct m b a hb fr
  simp [assignment,atom_pair b a P.1 P.2.1 P.2.2]

theorem tally_degree (H : SimpleGraph V) [DecidableRel H.Adj] (m : Profile) (lay : Layout H m)
    (degree : DegreeLayout H) (a : V) (ha : Inner a) :
    tally ((incident a).map (assignment H))=target m a := by
  have p8 (x : V) : H.Adj x 8 ↔ inPort m 0 x := by rw [H.adj_comm,lay.1]; rfl
  have p9 (x : V) : H.Adj x 9 ↔ inPort m 1 x := by rw [H.adj_comm,lay.2]; rfl
  have d := degree a
  have h8 : a≠8 := fun h=>((by decide : ¬Inner 8) (h ▸ ha))
  have h9 : a≠9 := fun h=>((by decide : ¬Inner 9) (h ▸ ha))
  rw [degree_sum,sumTen,if_neg (not_or.mpr ⟨h8,h9⟩),
      if_congr (p8 a) rfl rfl,if_congr (p9 a) rfl rfl] at d
  fin_cases a <;> try exact False.elim ((by decide : ¬Inner _) ha)
  · change tally (List.map (assignment H) [0,1,2,3,4,5,6]) = target m 0
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,tally,bump_decide,assignment]
    change ((if H.Adj 0 1 then (1:ℕ) else 0)+((if H.Adj 0 2 then (1:ℕ) else 0)+((if H.Adj 0 3 then (1:ℕ) else 0)+((if H.Adj 0 4 then (1:ℕ) else 0)+((if H.Adj 0 5 then (1:ℕ) else 0)+((if H.Adj 0 6 then (1:ℕ) else 0)+((if H.Adj 0 7 then (1:ℕ) else 0)+0)))))))=target m 0
    simp only [H.loopless.irrefl,if_false] at d
    unfold target
    by_cases h0 : inPort m 0 0 <;> by_cases h1 : inPort m 1 0 <;> simp [h0,h1] at d ⊢ <;> omega
  · change tally (List.map (assignment H) [0,7,8,9,10,11,12]) = target m 1
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,tally,bump_decide,assignment]
    change ((if H.Adj 0 1 then (1:ℕ) else 0)+((if H.Adj 1 2 then (1:ℕ) else 0)+((if H.Adj 1 3 then (1:ℕ) else 0)+((if H.Adj 1 4 then (1:ℕ) else 0)+((if H.Adj 1 5 then (1:ℕ) else 0)+((if H.Adj 1 6 then (1:ℕ) else 0)+((if H.Adj 1 7 then (1:ℕ) else 0)+0)))))))=target m 1
    rw [if_congr (H.adj_comm (u:=0) (v:=1)) rfl rfl]
    simp only [H.loopless.irrefl,if_false] at d
    unfold target
    by_cases h0 : inPort m 0 1 <;> by_cases h1 : inPort m 1 1 <;> simp [h0,h1] at d ⊢ <;> omega
  · change tally (List.map (assignment H) [1,7,13,14,15,16,17]) = target m 2
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,tally,bump_decide,assignment]
    change ((if H.Adj 0 2 then (1:ℕ) else 0)+((if H.Adj 1 2 then (1:ℕ) else 0)+((if H.Adj 2 3 then (1:ℕ) else 0)+((if H.Adj 2 4 then (1:ℕ) else 0)+((if H.Adj 2 5 then (1:ℕ) else 0)+((if H.Adj 2 6 then (1:ℕ) else 0)+((if H.Adj 2 7 then (1:ℕ) else 0)+0)))))))=target m 2
    rw [if_congr (H.adj_comm (u:=0) (v:=2)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=1) (v:=2)) rfl rfl]
    simp only [H.loopless.irrefl,if_false] at d
    unfold target
    by_cases h0 : inPort m 0 2 <;> by_cases h1 : inPort m 1 2 <;> simp [h0,h1] at d ⊢ <;> omega
  · change tally (List.map (assignment H) [2,8,13,18,19,20,21]) = target m 3
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,tally,bump_decide,assignment]
    change ((if H.Adj 0 3 then (1:ℕ) else 0)+((if H.Adj 1 3 then (1:ℕ) else 0)+((if H.Adj 2 3 then (1:ℕ) else 0)+((if H.Adj 3 4 then (1:ℕ) else 0)+((if H.Adj 3 5 then (1:ℕ) else 0)+((if H.Adj 3 6 then (1:ℕ) else 0)+((if H.Adj 3 7 then (1:ℕ) else 0)+0)))))))=target m 3
    rw [if_congr (H.adj_comm (u:=0) (v:=3)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=1) (v:=3)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=2) (v:=3)) rfl rfl]
    simp only [H.loopless.irrefl,if_false] at d
    unfold target
    by_cases h0 : inPort m 0 3 <;> by_cases h1 : inPort m 1 3 <;> simp [h0,h1] at d ⊢ <;> omega
  · change tally (List.map (assignment H) [3,9,14,18,22,23,24]) = target m 4
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,tally,bump_decide,assignment]
    change ((if H.Adj 0 4 then (1:ℕ) else 0)+((if H.Adj 1 4 then (1:ℕ) else 0)+((if H.Adj 2 4 then (1:ℕ) else 0)+((if H.Adj 3 4 then (1:ℕ) else 0)+((if H.Adj 4 5 then (1:ℕ) else 0)+((if H.Adj 4 6 then (1:ℕ) else 0)+((if H.Adj 4 7 then (1:ℕ) else 0)+0)))))))=target m 4
    rw [if_congr (H.adj_comm (u:=0) (v:=4)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=1) (v:=4)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=2) (v:=4)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=3) (v:=4)) rfl rfl]
    simp only [H.loopless.irrefl,if_false] at d
    unfold target
    by_cases h0 : inPort m 0 4 <;> by_cases h1 : inPort m 1 4 <;> simp [h0,h1] at d ⊢ <;> omega
  · change tally (List.map (assignment H) [4,10,15,19,22,25,26]) = target m 5
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,tally,bump_decide,assignment]
    change ((if H.Adj 0 5 then (1:ℕ) else 0)+((if H.Adj 1 5 then (1:ℕ) else 0)+((if H.Adj 2 5 then (1:ℕ) else 0)+((if H.Adj 3 5 then (1:ℕ) else 0)+((if H.Adj 4 5 then (1:ℕ) else 0)+((if H.Adj 5 6 then (1:ℕ) else 0)+((if H.Adj 5 7 then (1:ℕ) else 0)+0)))))))=target m 5
    rw [if_congr (H.adj_comm (u:=0) (v:=5)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=1) (v:=5)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=2) (v:=5)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=3) (v:=5)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=4) (v:=5)) rfl rfl]
    simp only [H.loopless.irrefl,if_false] at d
    unfold target
    by_cases h0 : inPort m 0 5 <;> by_cases h1 : inPort m 1 5 <;> simp [h0,h1] at d ⊢ <;> omega
  · change tally (List.map (assignment H) [5,11,16,20,23,25,27]) = target m 6
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,tally,bump_decide,assignment]
    change ((if H.Adj 0 6 then (1:ℕ) else 0)+((if H.Adj 1 6 then (1:ℕ) else 0)+((if H.Adj 2 6 then (1:ℕ) else 0)+((if H.Adj 3 6 then (1:ℕ) else 0)+((if H.Adj 4 6 then (1:ℕ) else 0)+((if H.Adj 5 6 then (1:ℕ) else 0)+((if H.Adj 6 7 then (1:ℕ) else 0)+0)))))))=target m 6
    rw [if_congr (H.adj_comm (u:=0) (v:=6)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=1) (v:=6)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=2) (v:=6)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=3) (v:=6)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=4) (v:=6)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=5) (v:=6)) rfl rfl]
    simp only [H.loopless.irrefl,if_false] at d
    unfold target
    by_cases h0 : inPort m 0 6 <;> by_cases h1 : inPort m 1 6 <;> simp [h0,h1] at d ⊢ <;> omega
  · change tally (List.map (assignment H) [6,12,17,21,24,26,27]) = target m 7
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,tally,bump_decide,assignment]
    change ((if H.Adj 0 7 then (1:ℕ) else 0)+((if H.Adj 1 7 then (1:ℕ) else 0)+((if H.Adj 2 7 then (1:ℕ) else 0)+((if H.Adj 3 7 then (1:ℕ) else 0)+((if H.Adj 4 7 then (1:ℕ) else 0)+((if H.Adj 5 7 then (1:ℕ) else 0)+((if H.Adj 6 7 then (1:ℕ) else 0)+0)))))))=target m 7
    rw [if_congr (H.adj_comm (u:=0) (v:=7)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=1) (v:=7)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=2) (v:=7)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=3) (v:=7)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=4) (v:=7)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=5) (v:=7)) rfl rfl]
    rw [if_congr (H.adj_comm (u:=6) (v:=7)) rfl rfl]
    simp only [H.loopless.irrefl,if_false] at d
    unfold target
    by_cases h0 : inPort m 0 7 <;> by_cases h1 : inPort m 1 7 <;> simp [h0,h1] at d ⊢ <;> omega

#print axioms tally_degree
#print axioms key_of_assignment
end CubicAttachment.TenTwoExit
