import EightTwoExitModels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! Translate between the graph hypotheses and the small Boolean board. -/
namespace CubicAttachment.EightTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

def TriFree (G : SimpleGraph V) : Prop := ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c

def encode (G : SimpleGraph V) [DecidableRel G.Adj] : Word :=
  BitVec.ofBool (decide (G.Adj 6 7)) ++
  BitVec.ofBool (decide (G.Adj 5 7)) ++
  BitVec.ofBool (decide (G.Adj 5 6)) ++
  BitVec.ofBool (decide (G.Adj 4 7)) ++
  BitVec.ofBool (decide (G.Adj 4 6)) ++
  BitVec.ofBool (decide (G.Adj 4 5)) ++
  BitVec.ofBool (decide (G.Adj 3 7)) ++
  BitVec.ofBool (decide (G.Adj 3 6)) ++
  BitVec.ofBool (decide (G.Adj 3 5)) ++
  BitVec.ofBool (decide (G.Adj 3 4)) ++
  BitVec.ofBool (decide (G.Adj 2 7)) ++
  BitVec.ofBool (decide (G.Adj 2 6)) ++
  BitVec.ofBool (decide (G.Adj 2 5)) ++
  BitVec.ofBool (decide (G.Adj 2 4)) ++
  BitVec.ofBool (decide (G.Adj 1 7)) ++
  BitVec.ofBool (decide (G.Adj 1 6)) ++
  BitVec.ofBool (decide (G.Adj 1 5)) ++
  BitVec.ofBool (decide (G.Adj 1 4))

theorem anchored_model (G : SimpleGraph V) [DecidableRel G.Adj]
    (ha : Anchored G) (ht : TriFree G) : G=model (encode G) := by
  have n1 := (ha 1).2 (by decide)
  have n2 := (ha 2).2 (by decide)
  have n3 := (ha 3).2 (by decide)
  have m0 : x (encode G) 0=decide (G.Adj 1 4) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m1 : x (encode G) 1=decide (G.Adj 1 5) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m2 : x (encode G) 2=decide (G.Adj 1 6) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m3 : x (encode G) 3=decide (G.Adj 1 7) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m4 : x (encode G) 4=decide (G.Adj 2 4) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m5 : x (encode G) 5=decide (G.Adj 2 5) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m6 : x (encode G) 6=decide (G.Adj 2 6) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m7 : x (encode G) 7=decide (G.Adj 2 7) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m8 : x (encode G) 8=decide (G.Adj 3 4) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m9 : x (encode G) 9=decide (G.Adj 3 5) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m10 : x (encode G) 10=decide (G.Adj 3 6) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m11 : x (encode G) 11=decide (G.Adj 3 7) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m12 : x (encode G) 12=decide (G.Adj 4 5) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m13 : x (encode G) 13=decide (G.Adj 4 6) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m14 : x (encode G) 14=decide (G.Adj 4 7) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m15 : x (encode G) 15=decide (G.Adj 5 6) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m16 : x (encode G) 16=decide (G.Adj 5 7) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have m17 : x (encode G) 17=decide (G.Adj 6 7) := by
    simp only [x,encode,BitVec.getLsbD_append,BitVec.getLsbD_ofBool,Nat.reduceLT,Nat.reduceSub,if_true,if_false,Bool.true_and]; rfl
  have one (u v : V) (lt : u.val<v.val) : G.Adj u v↔(model (encode G)).Adj u v := by
    fin_cases u <;> fin_cases v <;> norm_num at lt
    · change G.Adj 0 1 ↔ true=true
      simp [n1]
    · change G.Adj 0 2 ↔ true=true
      simp [n2]
    · change G.Adj 0 3 ↔ true=true
      simp [n3]
    · change G.Adj 0 4 ↔ false=true
      rw [ha 4]; decide
    · change G.Adj 0 5 ↔ false=true
      rw [ha 5]; decide
    · change G.Adj 0 6 ↔ false=true
      rw [ha 6]; decide
    · change G.Adj 0 7 ↔ false=true
      rw [ha 7]; decide
    · change G.Adj 1 2 ↔ false=true
      simp [ht 0 1 2 n1 n2]
    · change G.Adj 1 3 ↔ false=true
      simp [ht 0 1 3 n1 n3]
    · change G.Adj 1 4 ↔ x (encode G) 0 = true
      simp only [m0,decide_eq_true_eq]
    · change G.Adj 1 5 ↔ x (encode G) 1 = true
      simp only [m1,decide_eq_true_eq]
    · change G.Adj 1 6 ↔ x (encode G) 2 = true
      simp only [m2,decide_eq_true_eq]
    · change G.Adj 1 7 ↔ x (encode G) 3 = true
      simp only [m3,decide_eq_true_eq]
    · change G.Adj 2 3 ↔ false=true
      simp [ht 0 2 3 n2 n3]
    · change G.Adj 2 4 ↔ x (encode G) 4 = true
      simp only [m4,decide_eq_true_eq]
    · change G.Adj 2 5 ↔ x (encode G) 5 = true
      simp only [m5,decide_eq_true_eq]
    · change G.Adj 2 6 ↔ x (encode G) 6 = true
      simp only [m6,decide_eq_true_eq]
    · change G.Adj 2 7 ↔ x (encode G) 7 = true
      simp only [m7,decide_eq_true_eq]
    · change G.Adj 3 4 ↔ x (encode G) 8 = true
      simp only [m8,decide_eq_true_eq]
    · change G.Adj 3 5 ↔ x (encode G) 9 = true
      simp only [m9,decide_eq_true_eq]
    · change G.Adj 3 6 ↔ x (encode G) 10 = true
      simp only [m10,decide_eq_true_eq]
    · change G.Adj 3 7 ↔ x (encode G) 11 = true
      simp only [m11,decide_eq_true_eq]
    · change G.Adj 4 5 ↔ x (encode G) 12 = true
      simp only [m12,decide_eq_true_eq]
    · change G.Adj 4 6 ↔ x (encode G) 13 = true
      simp only [m13,decide_eq_true_eq]
    · change G.Adj 4 7 ↔ x (encode G) 14 = true
      simp only [m14,decide_eq_true_eq]
    · change G.Adj 5 6 ↔ x (encode G) 15 = true
      simp only [m15,decide_eq_true_eq]
    · change G.Adj 5 7 ↔ x (encode G) 16 = true
      simp only [m16,decide_eq_true_eq]
    · change G.Adj 6 7 ↔ x (encode G) 17 = true
      simp only [m17,decide_eq_true_eq]

  ext u v
  rcases lt_trichotomy u.val v.val with h|h|h
  · exact one u v h
  · obtain rfl : u=v := Fin.ext h
    simp
  · rw [G.adj_comm,(model (encode G)).adj_comm]
    exact one v u h

private theorem count_deg (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    G.degree a=∑ b : V, (if G.Adj a b then (1:ℕ) else 0) := by
  rw [←card_neighborFinset_eq_degree,card_eq_sum_ones,←sum_filter]
  congr 1
  ext b
  simp

private theorem cast_if (b : Bool) :
    BitVec.ofNat 6 (if b then (1:ℕ) else 0)=(if b then 1#6 else 0#6) := by cases b <;> rfl

private theorem cast_degree0 (w : Word) :
    BitVec.ofNat 6 ((model w).degree 0)=d0 w := by
  rw [count_deg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_succ, Fin.cons_zero]
  change BitVec.ofNat 6 ((if false then (1:ℕ) else 0) + ((if true then (1:ℕ) else 0) + ((if true then (1:ℕ) else 0) + ((if true then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + (0)))))))))=d0 w
  simp [BitVec.ofNat_add,cast_if,BitVec.add_assoc,d0]

private theorem cast_degree1 (w : Word) :
    BitVec.ofNat 6 ((model w).degree 1)=d1 w := by
  rw [count_deg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_succ, Fin.cons_zero]
  change BitVec.ofNat 6 ((if true then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if x w 0 then (1:ℕ) else 0) + ((if x w 1 then (1:ℕ) else 0) + ((if x w 2 then (1:ℕ) else 0) + ((if x w 3 then (1:ℕ) else 0) + (0)))))))))=d1 w
  simp [BitVec.ofNat_add,cast_if,BitVec.add_assoc,d1]

private theorem cast_degree2 (w : Word) :
    BitVec.ofNat 6 ((model w).degree 2)=d2 w := by
  rw [count_deg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_succ, Fin.cons_zero]
  change BitVec.ofNat 6 ((if true then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if x w 4 then (1:ℕ) else 0) + ((if x w 5 then (1:ℕ) else 0) + ((if x w 6 then (1:ℕ) else 0) + ((if x w 7 then (1:ℕ) else 0) + (0)))))))))=d2 w
  simp [BitVec.ofNat_add,cast_if,BitVec.add_assoc,d2]

private theorem cast_degree3 (w : Word) :
    BitVec.ofNat 6 ((model w).degree 3)=d3 w := by
  rw [count_deg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_succ, Fin.cons_zero]
  change BitVec.ofNat 6 ((if true then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if x w 8 then (1:ℕ) else 0) + ((if x w 9 then (1:ℕ) else 0) + ((if x w 10 then (1:ℕ) else 0) + ((if x w 11 then (1:ℕ) else 0) + (0)))))))))=d3 w
  simp [BitVec.ofNat_add,cast_if,BitVec.add_assoc,d3]

private theorem cast_degree4 (w : Word) :
    BitVec.ofNat 6 ((model w).degree 4)=d4 w := by
  rw [count_deg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_succ, Fin.cons_zero]
  change BitVec.ofNat 6 ((if false then (1:ℕ) else 0) + ((if x w 0 then (1:ℕ) else 0) + ((if x w 4 then (1:ℕ) else 0) + ((if x w 8 then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if x w 12 then (1:ℕ) else 0) + ((if x w 13 then (1:ℕ) else 0) + ((if x w 14 then (1:ℕ) else 0) + (0)))))))))=d4 w
  simp [BitVec.ofNat_add,cast_if,BitVec.add_assoc,d4]

private theorem cast_degree5 (w : Word) :
    BitVec.ofNat 6 ((model w).degree 5)=d5 w := by
  rw [count_deg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_succ, Fin.cons_zero]
  change BitVec.ofNat 6 ((if false then (1:ℕ) else 0) + ((if x w 1 then (1:ℕ) else 0) + ((if x w 5 then (1:ℕ) else 0) + ((if x w 9 then (1:ℕ) else 0) + ((if x w 12 then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if x w 15 then (1:ℕ) else 0) + ((if x w 16 then (1:ℕ) else 0) + (0)))))))))=d5 w
  simp [BitVec.ofNat_add,cast_if,BitVec.add_assoc,d5]

private theorem cast_degree6 (w : Word) :
    BitVec.ofNat 6 ((model w).degree 6)=d6 w := by
  rw [count_deg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_succ, Fin.cons_zero]
  change BitVec.ofNat 6 ((if false then (1:ℕ) else 0) + ((if x w 2 then (1:ℕ) else 0) + ((if x w 6 then (1:ℕ) else 0) + ((if x w 10 then (1:ℕ) else 0) + ((if x w 13 then (1:ℕ) else 0) + ((if x w 15 then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + ((if x w 17 then (1:ℕ) else 0) + (0)))))))))=d6 w
  simp [BitVec.ofNat_add,cast_if,BitVec.add_assoc,d6]

private theorem cast_degree7 (w : Word) :
    BitVec.ofNat 6 ((model w).degree 7)=d7 w := by
  rw [count_deg]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_succ, Fin.cons_zero]
  change BitVec.ofNat 6 ((if false then (1:ℕ) else 0) + ((if x w 3 then (1:ℕ) else 0) + ((if x w 7 then (1:ℕ) else 0) + ((if x w 11 then (1:ℕ) else 0) + ((if x w 14 then (1:ℕ) else 0) + ((if x w 16 then (1:ℕ) else 0) + ((if x w 17 then (1:ℕ) else 0) + ((if false then (1:ℕ) else 0) + (0)))))))))=d7 w
  simp [BitVec.ofNat_add,cast_if,BitVec.add_assoc,d7]

private theorem cast_key (a b c : Bool) :
    BitVec.ofNat 3 (a.toNat+2*(b.toNat+2*(c.toNat+2*0))) =
      (if a then 1#3 else 0#3)+(if b then 2#3 else 0#3)+(if c then 4#3 else 0#3) ∧
    a.toNat+2*(b.toNat+2*(c.toNat+2*0))<8 := by
  cases a <;> cases b <;> cases c <;> decide

private theorem decBool (a : Bool) : decide (a=true)=a := by cases a <;> rfl

private theorem key_eq4 (w : Word) : key (model w) 4=(k4 w).toNat := by
  have K := cast_key (x w 0) (x w 4) (x w 8)
  change ((decide (x w 0 = true)).toNat + 2 * ((decide (x w 4 = true)).toNat + 2 * ((decide (x w 8 = true)).toNat + 2 * 0))) = (k4 w).toNat
  simp only [decBool]
  unfold k4
  rw [←K.1, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt K.2).symm

private theorem key_eq5 (w : Word) : key (model w) 5=(k5 w).toNat := by
  have K := cast_key (x w 1) (x w 5) (x w 9)
  change ((decide (x w 1 = true)).toNat + 2 * ((decide (x w 5 = true)).toNat + 2 * ((decide (x w 9 = true)).toNat + 2 * 0))) = (k5 w).toNat
  simp only [decBool]
  unfold k5
  rw [←K.1, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt K.2).symm

private theorem key_eq6 (w : Word) : key (model w) 6=(k6 w).toNat := by
  have K := cast_key (x w 2) (x w 6) (x w 10)
  change ((decide (x w 2 = true)).toNat + 2 * ((decide (x w 6 = true)).toNat + 2 * ((decide (x w 10 = true)).toNat + 2 * 0))) = (k6 w).toNat
  simp only [decBool]
  unfold k6
  rw [←K.1, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt K.2).symm

private theorem key_eq7 (w : Word) : key (model w) 7=(k7 w).toNat := by
  have K := cast_key (x w 3) (x w 7) (x w 11)
  change ((decide (x w 3 = true)).toNat + 2 * ((decide (x w 7 = true)).toNat + 2 * ((decide (x w 11 = true)).toNat + 2 * 0))) = (k7 w).toNat
  simp only [decBool]
  unfold k7
  rw [←K.1, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt K.2).symm

theorem model_board_OK (w : Word)
    (deg : ∀ a,(model w).degree a=2 ∨ (model w).degree a=3)
    (sum : (∑ a,(model w).degree a)=22)
    (sorted : SortedKeys (model w)) (tri : TriFree (model w)) : BoardOK w := by
  unfold BoardOK
  have a0 : d0 w=2#6 ∨ d0 w=3#6 := by
    rw [←cast_degree0 w]
    rcases deg 0 with h|h <;> simp [h]
  have a1 : d1 w=2#6 ∨ d1 w=3#6 := by
    rw [←cast_degree1 w]
    rcases deg 1 with h|h <;> simp [h]
  have a2 : d2 w=2#6 ∨ d2 w=3#6 := by
    rw [←cast_degree2 w]
    rcases deg 2 with h|h <;> simp [h]
  have a3 : d3 w=2#6 ∨ d3 w=3#6 := by
    rw [←cast_degree3 w]
    rcases deg 3 with h|h <;> simp [h]
  have a4 : d4 w=2#6 ∨ d4 w=3#6 := by
    rw [←cast_degree4 w]
    rcases deg 4 with h|h <;> simp [h]
  have a5 : d5 w=2#6 ∨ d5 w=3#6 := by
    rw [←cast_degree5 w]
    rcases deg 5 with h|h <;> simp [h]
  have a6 : d6 w=2#6 ∨ d6 w=3#6 := by
    rw [←cast_degree6 w]
    rcases deg 6 with h|h <;> simp [h]
  have a7 : d7 w=2#6 ∨ d7 w=3#6 := by
    rw [←cast_degree7 w]
    rcases deg 7 with h|h <;> simp [h]
  have ds : d0 w + d1 w + d2 w + d3 w + d4 w + d5 w + d6 w + d7 w=22#6 := by
    rw [←cast_degree0 w, ←cast_degree1 w, ←cast_degree2 w, ←cast_degree3 w, ←cast_degree4 w, ←cast_degree5 w, ←cast_degree6 w, ←cast_degree7 w]
    rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
        BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using congrArg (BitVec.ofNat 6) sum
  have s4 : k4 w≤k5 w := by
    rw [BitVec.le_def,←key_eq4,←key_eq5]
    exact sorted 4 5 (by decide) (by decide) (by decide)
  have s5 : k5 w≤k6 w := by
    rw [BitVec.le_def,←key_eq5,←key_eq6]
    exact sorted 5 6 (by decide) (by decide) (by decide)
  have s6 : k6 w≤k7 w := by
    rw [BitVec.le_def,←key_eq6,←key_eq7]
    exact sorted 6 7 (by decide) (by decide) (by decide)
  have t145 : ¬ (x w 0=true ∧ x w 1=true ∧ x w 12=true) := by
    intro h
    exact tri 1 4 5 (h.1) (h.2.1) (h.2.2)
  have t146 : ¬ (x w 0=true ∧ x w 2=true ∧ x w 13=true) := by
    intro h
    exact tri 1 4 6 (h.1) (h.2.1) (h.2.2)
  have t147 : ¬ (x w 0=true ∧ x w 3=true ∧ x w 14=true) := by
    intro h
    exact tri 1 4 7 (h.1) (h.2.1) (h.2.2)
  have t156 : ¬ (x w 1=true ∧ x w 2=true ∧ x w 15=true) := by
    intro h
    exact tri 1 5 6 (h.1) (h.2.1) (h.2.2)
  have t157 : ¬ (x w 1=true ∧ x w 3=true ∧ x w 16=true) := by
    intro h
    exact tri 1 5 7 (h.1) (h.2.1) (h.2.2)
  have t167 : ¬ (x w 2=true ∧ x w 3=true ∧ x w 17=true) := by
    intro h
    exact tri 1 6 7 (h.1) (h.2.1) (h.2.2)
  have t245 : ¬ (x w 4=true ∧ x w 5=true ∧ x w 12=true) := by
    intro h
    exact tri 2 4 5 (h.1) (h.2.1) (h.2.2)
  have t246 : ¬ (x w 4=true ∧ x w 6=true ∧ x w 13=true) := by
    intro h
    exact tri 2 4 6 (h.1) (h.2.1) (h.2.2)
  have t247 : ¬ (x w 4=true ∧ x w 7=true ∧ x w 14=true) := by
    intro h
    exact tri 2 4 7 (h.1) (h.2.1) (h.2.2)
  have t256 : ¬ (x w 5=true ∧ x w 6=true ∧ x w 15=true) := by
    intro h
    exact tri 2 5 6 (h.1) (h.2.1) (h.2.2)
  have t257 : ¬ (x w 5=true ∧ x w 7=true ∧ x w 16=true) := by
    intro h
    exact tri 2 5 7 (h.1) (h.2.1) (h.2.2)
  have t267 : ¬ (x w 6=true ∧ x w 7=true ∧ x w 17=true) := by
    intro h
    exact tri 2 6 7 (h.1) (h.2.1) (h.2.2)
  have t345 : ¬ (x w 8=true ∧ x w 9=true ∧ x w 12=true) := by
    intro h
    exact tri 3 4 5 (h.1) (h.2.1) (h.2.2)
  have t346 : ¬ (x w 8=true ∧ x w 10=true ∧ x w 13=true) := by
    intro h
    exact tri 3 4 6 (h.1) (h.2.1) (h.2.2)
  have t347 : ¬ (x w 8=true ∧ x w 11=true ∧ x w 14=true) := by
    intro h
    exact tri 3 4 7 (h.1) (h.2.1) (h.2.2)
  have t356 : ¬ (x w 9=true ∧ x w 10=true ∧ x w 15=true) := by
    intro h
    exact tri 3 5 6 (h.1) (h.2.1) (h.2.2)
  have t357 : ¬ (x w 9=true ∧ x w 11=true ∧ x w 16=true) := by
    intro h
    exact tri 3 5 7 (h.1) (h.2.1) (h.2.2)
  have t367 : ¬ (x w 10=true ∧ x w 11=true ∧ x w 17=true) := by
    intro h
    exact tri 3 6 7 (h.1) (h.2.1) (h.2.2)
  have t456 : ¬ (x w 12=true ∧ x w 13=true ∧ x w 15=true) := by
    intro h
    exact tri 4 5 6 (h.1) (h.2.1) (h.2.2)
  have t457 : ¬ (x w 12=true ∧ x w 14=true ∧ x w 16=true) := by
    intro h
    exact tri 4 5 7 (h.1) (h.2.1) (h.2.2)
  have t467 : ¬ (x w 13=true ∧ x w 14=true ∧ x w 17=true) := by
    intro h
    exact tri 4 6 7 (h.1) (h.2.1) (h.2.2)
  have t567 : ¬ (x w 15=true ∧ x w 16=true ∧ x w 17=true) := by
    intro h
    exact tri 5 6 7 (h.1) (h.2.1) (h.2.2)
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,ds,s4,s5,s6,t145,t146,t147,t156,t157,t167,t245,t246,t247,t256,t257,t267,t345,t346,t347,t356,t357,t367,t456,t457,t467,t567⟩

#print axioms model_board_OK
#print axioms anchored_model
end CubicAttachment.EightTwoExit
