import CardinalityNinePartitionMarks
import CardinalityNineMarkedOcticMap
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

def pairLane (meet : Bool) (i : Fin 4) : ℕ × ℕ :=
  if meet then
    if i.val = 0 then (0,2) else if i.val = 1 then (2,2) else if i.val = 2 then (4,4) else (8,1)
  else
    if i.val = 0 then (0,3) else if i.val = 1 then (3,3) else if i.val = 2 then (6,3) else (9,0)

def pairMask (meet : Bool) (i : Fin 4) (n : ℕ) : ℕ :=
  (2^n-1) <<< (pairLane meet i).1

def pairFull (meet : Bool) (i : Fin 4) : Finset (Fin 9) :=
  bitset (pairMask meet i (pairLane meet i).2)

def pairPrefix (meet : Bool) (i : Fin 4) (n : ℕ) : Finset (Fin 9) :=
  bitset (pairMask meet i n)

def pairMarkedMask (meet : Bool) (p q r : ℕ) : ℕ :=
  pairMask meet 0 p ||| pairMask meet 1 q ||| pairMask meet 2 r ||| (if meet then 256 else 0)

def firstSexticMask (meet : Bool) : ℕ := if meet then 252 else 504
def secondSexticMask (meet : Bool) : ℕ := if meet then 243 else 455

theorem pairFull_disjoint : ∀ t : Bool, ∀ i j : Fin 4, i ≠ j → Disjoint (pairFull t i) (pairFull t j) :=
  by decide +kernel

theorem pairPrefix_info : ∀ t : Bool, ∀ i : Fin 4, ∀ n : Fin 5, n.val ≤ (pairLane t i).2 →
    pairPrefix t i n.val ⊆ pairFull t i ∧ (pairPrefix t i n.val).card = n.val ∧
    bits (pairPrefix t i n.val) = pairMask t i n.val := by decide +kernel

theorem pairFull_info : ∀ t : Bool, ∀ i : Fin 4,
    (pairFull t i).card = (pairLane t i).2 ∧ bits (pairFull t i) = pairMask t i (pairLane t i).2 :=
  by decide +kernel

theorem pair_mask_decode : ∀ t : Bool,
    (511 ^^^ (bits (pairFull t 0) ||| bits (pairFull t 3))) = firstSexticMask t ∧
    (511 ^^^ (bits (pairFull t 1) ||| bits (pairFull t 3))) = secondSexticMask t ∧
    pairMask t 3 (pairLane t 3).2 = (if t then 256 else 0) := by decide +kernel

end UnionClosedBoundary.NineMask

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

theorem four_region_encodes_all
    (U X A B C Z : Finset V) (t : Bool)
    (hU : U.card = 9) (xU : X ⊆ U)
    (sA : A ⊆ U) (sB : B ⊆ U) (sC : C ⊆ U) (sZ : Z ⊆ U)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dAZ : Disjoint A Z)
    (dBC : Disjoint B C) (dBZ : Disjoint B Z) (dCZ : Disjoint C Z)
    (cover : A ∪ B ∪ C ∪ Z = U)
    (a : A.card = (pairLane t 0).2) (b : B.card = (pairLane t 1).2)
    (c : C.card = (pairLane t 2).2) (z : Z.card = (pairLane t 3).2)
    (zX : Z ⊆ X) :
    ∃ enc : Finset V → ℕ,
      (∀ M, enc M < 512) ∧
      (∀ M ⊆ U, width (enc M) = M.card) ∧
      (∀ x < 512, ∃ M ⊆ U, enc M = x) ∧
      (∀ M N, enc (M ∪ N) = enc M ||| enc N) ∧
      (∀ M ⊆ U, ∀ N ⊆ U, enc M = enc N → M = N) ∧
      (∀ M N, enc (M ∩ N) = enc M &&& enc N) ∧
      enc (U \ (A ∪ Z)) = firstSexticMask t ∧
      enc (U \ (B ∪ Z)) = secondSexticMask t ∧
      enc X = pairMarkedMask t (A ∩ X).card (B ∩ X).card (C ∩ X).card := by
  classical
  let G (i : Fin 4) : Finset V :=
    if i.val = 0 then A else if i.val = 1 then B else if i.val = 2 then C else Z
  have sg (i : Fin 4) : G i ⊆ U := by fin_cases i <;> assumption
  have dg (i j : Fin 4) (h : i ≠ j) : Disjoint (G i) (G j) := by
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact False.elim (h rfl)
      | exact dAB
      | exact dAC
      | exact dAZ
      | exact dBC
      | exact dBZ
      | exact dCZ
      | exact dAB.symm
      | exact dAC.symm
      | exact dAZ.symm
      | exact dBC.symm
      | exact dBZ.symm
      | exact dCZ.symm
  have gg (i : Fin 4) : (G i).card = (pairLane t i).2 := by fin_cases i <;> assumption
  have mk (i : Fin 4) : (G i ∩ X).card ≤ (pairLane t i).2 :=
    (card_le_card inter_subset_left).trans_eq (gg i)
  have hSpan : ∀ t : Bool, ∀ i : Fin 4, (pairLane t i).2 ≤ 4 := by decide +kernel
  let W (i : Fin 4) : Fin 5 := ⟨(G i ∩ X).card,(mk i).trans_lt (by have := hSpan t i; omega)⟩
  let T (i : Fin 4) := pairPrefix t i (W i).val
  have pre (i : Fin 4) := pairPrefix_info t i (W i) (mk i)
  obtain ⟨f,lim,rank,surj,join,inj,inter,part,mrk⟩ :=
    encode_nine_regions_and_marks U X hU G (pairFull t) T sg dg (pairFull_disjoint t)
      (fun i => (pre i).1) (fun i => (gg i).trans (pairFull_info t i).1.symm)
      (fun i => (pre i).2.1.symm)
  have top : f U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have emp : f (∅ : Finset V) = 0 := widthZero _ (lim _) (rank _ (empty_subset _))
  have fk (i : Fin 4) : f (G i ∩ X) = pairMask t i (G i ∩ X).card :=
    (mrk i).trans (pre i).2.2
  have xeq : X = (A ∩ X) ∪ (B ∩ X) ∪ (C ∩ X) ∪ (Z ∩ X) := by
    ext y
    simp only [mem_union,mem_inter]
    constructor
    · intro h
      have hy : y ∈ A ∪ B ∪ C ∪ Z := cover.symm ▸ xU h
      simp only [mem_union] at hy
      tauto
    · tauto
  obtain ⟨e0,e1,ez⟩ := pair_mask_decode t
  refine ⟨f,lim,rank,surj,join,inj,inter,?_,?_,?_⟩
  · rw [encoded_nine_complement U (A ∪ Z) f (union_subset sA sZ) top emp join inter,join]
    have va : f A = bits (pairFull t 0) := part 0
    have vz : f Z = bits (pairFull t 3) := part 3
    rw [va,vz,e0]
  · rw [encoded_nine_complement U (B ∪ Z) f (union_subset sB sZ) top emp join inter,join]
    have vb : f B = bits (pairFull t 1) := part 1
    have vz : f Z = bits (pairFull t 3) := part 3
    rw [vb,vz,e1]
  · conv_lhs => rw [xeq]
    rw [join,join,join]
    have ma : f (A ∩ X) = pairMask t 0 (A ∩ X).card := fk 0
    have mb : f (B ∩ X) = pairMask t 1 (B ∩ X).card := fk 1
    have mc : f (C ∩ X) = pairMask t 2 (C ∩ X).card := fk 2
    have mz : f (Z ∩ X) = pairMask t 3 (Z ∩ X).card := fk 3
    rw [ma,mb,mc,mz,inter_eq_left.mpr zX,z,ez]
    rfl

#print axioms four_region_encodes_all
end UnionClosedBoundary
