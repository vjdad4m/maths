import CardinalityEightTwoSevenDenseCore

namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven

def quadsFast : List ℕ := [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,
  92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,
  172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240]

private theorem quadsFast_eq : quadsFast = ((List.range 256).filter (fun a => width a == 4)) := by decide +kernel

def fastHigh (a b : ℕ) : Bool :=
  let w := a ||| b
  w == 127 || w == 191 || w == 255

def fastGood (a b c x y : ℕ) : Bool :=
  let w := x ||| y
  decide (width w ≤ 5) || w == a || w == b || w == c || w == 127 || w == 191 || w == 255

def fastBoard (a b c : ℕ) : List ℕ :=
  quadsFast.filter fun x => fastGood a b c x a && fastGood a b c x b && fastGood a b c x c

private theorem fastGood_eq (a b c : ℕ) :
    fastGood a b c = good {a,b,c} := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [fastGood,good,allows,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    mem_insert,mem_singleton]
  tauto

private theorem fastBoard_eq (a b c : ℕ) : fastBoard a b c = board {a,b,c} 4 := by
  unfold fastBoard board
  rw [quadsFast_eq,fastGood_eq,List.filter_filter]
  apply congrArg (fun fn => (List.range 256).filter fn)
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [good,decide_eq_true_eq,Bool.and_eq_true,mem_insert,mem_singleton]
  refine ⟨?_,?_⟩
  · rintro ⟨⟨⟨ha,hb⟩,hc⟩,h4⟩
    exact ⟨h4,fun s hs => by rcases hs with rfl|rfl|rfl <;> assumption⟩
  · rintro ⟨h4,h⟩
    exact ⟨⟨⟨h a (Or.inl rfl),h b (Or.inr (Or.inl rfl))⟩,h c (Or.inr (Or.inr rfl))⟩,h4⟩

def fastProfile (a b c : ℕ) : Prop :=
  let l := fastBoard a b c
  l.length ≤ 24 ∨ pairCapacity (fastGood a b c) 256 l ≤ 24

instance (a b c : ℕ) : Decidable (fastProfile a b c) := by unfold fastProfile; infer_instance

theorem cap_from_fast (a b c : ℕ) (h : fastProfile a b c)
    (R : Finset ℕ) (hm : ∀ x ∈ R, x ∈ board {a,b,c} 4)
    (hg : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → good {a,b,c} x y = true) :
    R.card ≤ 24 := by
  rcases h with hs|hp
  · rw [fastBoard_eq] at hs
    exact ((card_le_card (fun x hx => List.mem_toFinset.mpr (hm x hx))).trans
      (List.toFinset_card_le _)).trans hs
  · rw [fastBoard_eq,fastGood_eq] at hp
    exact (pairCapacity_sound _ 256 _ R hm hg).trans hp

theorem actual_high_pair (a b : ℕ) (ha : a ∈ sixMasks) (hb : b ∈ sixMasks) (h : a < b)
    (hc : width (a ||| b) ≤ 5 ∨ width (a ||| b) = 6 ∨
      a ||| b = 127 ∨ a ||| b = 191 ∨ a ||| b = 255) : fastHigh a b = true := by
  have h' : ∀ a ∈ sixMasks, ∀ b ∈ sixMasks, a < b → 7 ≤ width (a ||| b) := by decide +kernel
  have hf := h' a ha b hb h
  unfold fastHigh
  simp only [Bool.or_eq_true,beq_iff_eq]
  rcases hc with h₁|h₂|h₃|h₄|h₅
  · omega
  · omega
  · exact Or.inl (Or.inl h₃)
  · exact Or.inl (Or.inr h₄)
  · exact Or.inr h₅

#print axioms cap_from_fast
#print axioms actual_high_pair
end UnionClosedBoundary.EightTwoSeven
