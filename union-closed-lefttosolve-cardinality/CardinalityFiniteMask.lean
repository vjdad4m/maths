import CardinalitySmall
import Mathlib.Logic.Equiv.Fintype

namespace UnionClosedBoundary.FiniteMask
open Finset

def decode (n a : ℕ) : Finset (Fin n) := univ.filter fun i => a.testBit i.val

noncomputable def code {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.toList.foldr (fun i (a : ℕ) => (2^i.val) ||| a) 0

private theorem foldBits_test {n : ℕ} (l : List (Fin n)) (j : ℕ) :
    (l.foldr (fun i (a : ℕ) => (2^i.val)|||a) 0).testBit j = true ↔
       ∃ i ∈ l, i.val=j := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (e|e)
      · exact ⟨i,Or.inl rfl,e⟩
      · obtain ⟨k,kL,r⟩ := e
        exact ⟨k,Or.inr kL,r⟩
    · rintro ⟨i,rfl|k,r⟩
      · exact Or.inl r
      · exact Or.inr ⟨i,k,r⟩

theorem code_test {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (code A).testBit j = true ↔ ∃ i ∈ A, i.val=j := by
  unfold code
  simp only [foldBits_test,mem_toList]

private theorem foldBits_lt {n : ℕ} (l : List (Fin n)) :
    l.foldr (fun i (a : ℕ) => 2^i.val ||| a) 0 < 2^n := by
  induction l with
  | nil => exact Nat.two_pow_pos _
  | cons i l ih =>
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) i.isLt) ih

theorem code_lt {n : ℕ} (A : Finset (Fin n)) : code A < 2^n := foldBits_lt _

theorem code_decode (n a : ℕ) (ha : a < 2^n) : code (decode n a) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [code_test]
  constructor
  · rintro ⟨j,jA,rfl⟩
    exact (mem_filter.mp jA).2
  · intro t
    have h : i<n := by
      by_contra! w
      have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) w
      rw [Nat.testBit_lt_two_pow (ha.trans_le p)] at t
      contradiction
    exact ⟨⟨i,h⟩,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩

theorem decode_code {n : ℕ} (A : Finset (Fin n)) : decode n (code A) = A := by
  ext i
  rw [decode,mem_filter,code_test]
  constructor
  · rintro ⟨_,j,hj,eq⟩
    exact Fin.ext eq ▸ hj
  · intro h
    exact ⟨mem_univ _,i,h,rfl⟩

theorem code_injective {n : ℕ} : Function.Injective (code : Finset (Fin n) → ℕ) := by
  intro A B h
  simpa only [decode_code] using congrArg (decode n) h

theorem decode_union (n a b : ℕ) : decode n (a ||| b) = decode n a ∪ decode n b := by
  ext i
  simp [decode,Nat.testBit_or]

theorem decode_inter (n a b : ℕ) : decode n (a &&& b) = decode n a ∩ decode n b := by
  ext i
  simp [decode,Nat.testBit_and]

theorem code_union {n : ℕ} (A B : Finset (Fin n)) : code (A ∪ B) = code A ||| code B := by
  have p := code_decode n _ (Nat.or_lt_two_pow (code_lt A) (code_lt B))
  rwa [decode_union,decode_code,decode_code] at p

theorem code_inter {n : ℕ} (A B : Finset (Fin n)) : code (A ∩ B) = code A &&& code B := by
  have p := code_decode n (code A &&& code B) (Nat.and_lt_two_pow (code A) (code_lt B))
  rwa [decode_inter,decode_code,decode_code] at p

theorem width_code {n : ℕ} (A : Finset (Fin n)) : (decode n (code A)).card = A.card := by rw [decode_code]

theorem code_empty {n : ℕ} : code (∅ : Finset (Fin n)) = 0 := by simp [code]

theorem code_singleton {n : ℕ} (i : Fin n) : code {i} = 2^i.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp [code_test,Nat.testBit_two_pow]

def full : ℕ → ℕ
  | 0 => 0
  | n+1 => full n ||| 2^n

theorem full_lt (n : ℕ) : full n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have g : (2:ℕ)^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.or_lt_two_pow (ih.trans g) g

theorem full_test_nat (n i : ℕ) : (full n).testBit i = true ↔ i<n := by
  induction n with
  | zero => simp [full]
  | succ n ih =>
    simp only [full,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
    omega

theorem full_test {n : ℕ} (i : Fin n) : (full n).testBit i.val = true :=
  (full_test_nat n _).mpr i.isLt

theorem full_is_code (n : ℕ) : code (univ : Finset (Fin n)) = full n := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [code_test,full_test_nat]
  exact ⟨fun ⟨i,_,e⟩ => e ▸ i.isLt,fun h => ⟨⟨j,h⟩,mem_univ _,rfl⟩⟩

theorem code_compl {n : ℕ} (A : Finset (Fin n)) :
    code (univ \ A) = full n ^^^ code A := by
  have e : decode n (full n ^^^ code A) = univ \ A := by
    ext i
    simp only [decode,mem_filter,mem_univ,true_and,Nat.testBit_xor,full_test,mem_sdiff]
    have g : (code A).testBit i.val=true ↔ i∈A := by
      rw [code_test]
      exact ⟨fun ⟨j,hj,e⟩ => Fin.ext e ▸ hj,fun h => ⟨i,h,rfl⟩⟩
    by_cases it : (code A).testBit i.val=true
    · simp [it,g.mp it]
    · have f : (code A).testBit i.val=false := by cases h : (code A).testBit i.val <;> simp_all
      simp [f]
      exact fun h => it (g.mpr h)
  rw [← e]
  exact code_decode _ _ (Nat.xor_lt_two_pow (full_lt _) (code_lt _))

#print axioms code_decode
#print axioms code_compl
end UnionClosedBoundary.FiniteMask
