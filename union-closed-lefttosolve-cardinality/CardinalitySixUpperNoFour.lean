import CardinalitySixUpperLP

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

inductive SixUpperUnsat : List (ℕ×Bool) → Type
  | leaf {S} (L : SixUpperCombo) (check : sixUpperPass S L) : SixUpperUnsat S
  | split {S} (a : ℕ) (off : SixUpperUnsat ((a,false)::S))
      (on : SixUpperUnsat ((a,true)::S)) : SixUpperUnsat S

private theorem sixUpperUnsat_sound {S} (P : SixUpperUnsat S) : SixUpperModel S → False := by
  induction P with
  | leaf combo valid =>
    intro M
    exact sixUpper_check_sound combo valid M
  | @split S a _ _ zero one =>
    intro M
    obtain ⟨v,binary,closed,known,bad,fixed⟩ := M
    rcases binary a with eq | eq
    · apply zero
      refine ⟨v,binary,closed,known,bad,?_⟩
      intro x b h
      rcases List.mem_cons.mp h with r | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
        exact eq
      · exact fixed _ _ h
    · apply one
      refine ⟨v,binary,closed,known,bad,?_⟩
      intro x b h
      rcases List.mem_cons.mp h with r | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
        exact eq
      · exact fixed _ _ h

private def sixUpperWitnessNode6 : SixUpperUnsat [(4,false), (2,false), (12,false), (6,false), (10,false), (1,false)] :=
  .leaf [
  (53, .score 0), (25, .score 1), (25, .score 2), (61, .score 3), (156, .union 3 8),
  (156, .union 5 8), (84, .union 8 17), (439, .union 17 24), (1813, .known 31), (540, .known 30),
  (1118, .known 29), (1118, .known 27), (357, .known 23), (1648, .known 15), (527, .fixed 1 false),
  (9, .fixed 10 false), (624, .fixed 6 false), (9, .fixed 12 false), (940, .fixed 2 false), (940, .fixed 4 false)] (by decide +kernel)

private def sixUpperWitnessNode7 : SixUpperUnsat [(4,true), (2,false), (12,false), (6,false), (10,false), (1,false)] :=
  .leaf [
  (16, .score 0), (3, .score 1), (27, .score 2), (11, .score 3), (195, .union 3 4),
  (291, .union 4 8), (54, .union 4 9), (246, .union 4 17), (102, .union 4 24), (54, .union 20 24),
  (632, .known 31), (240, .known 30), (511, .known 29), (3, .known 27), (338, .known 23),
  (575, .known 15), (220, .fixed 1 false), (275, .fixed 10 false), (3, .fixed 6 false), (154, .fixed 12 false),
  (415, .fixed 2 false), (837, .fixed 4 true)] (by decide +kernel)

private def sixUpperWitnessNode5 : SixUpperUnsat [(2,false), (12,false), (6,false), (10,false), (1,false)] := .split 4 sixUpperWitnessNode6 sixUpperWitnessNode7

private def sixUpperWitnessNode8 : SixUpperUnsat [(2,true), (12,false), (6,false), (10,false), (1,false)] :=
  .leaf [
  (11, .score 0), (19, .score 1), (8, .score 2), (2, .score 3), (206, .union 2 4),
  (39, .union 2 5), (293, .union 2 8), (138, .union 2 9), (135, .union 2 17), (111, .union 2 20),
  (39, .union 17 18), (447, .known 31), (169, .known 30), (2, .known 29), (239, .known 27),
  (362, .known 23), (406, .known 15), (156, .fixed 1 false), (295, .fixed 10 false), (109, .fixed 6 false),
  (194, .fixed 12 false), (884, .fixed 2 true)] (by decide +kernel)

private def sixUpperWitnessNode4 : SixUpperUnsat [(12,false), (6,false), (10,false), (1,false)] := .split 2 sixUpperWitnessNode5 sixUpperWitnessNode8

private def sixUpperWitnessNode9 : SixUpperUnsat [(12,true), (6,false), (10,false), (1,false)] :=
  .leaf [
  (11, .score 0), (7, .score 1), (23, .score 2), (23, .score 3), (29, .union 2 8),
  (380, .union 2 12), (139, .union 3 4), (139, .union 3 8), (3, .union 5 12), (3, .union 9 12),
  (56, .union 12 16), (186, .union 20 24), (714, .known 31), (424, .known 30), (495, .known 29),
  (157, .known 27), (157, .known 23), (649, .known 15), (358, .fixed 1 false), (90, .fixed 10 false),
  (62, .fixed 6 false), (655, .fixed 12 true)] (by decide +kernel)

private def sixUpperWitnessNode3 : SixUpperUnsat [(6,false), (10,false), (1,false)] := .split 12 sixUpperWitnessNode4 sixUpperWitnessNode9

private def sixUpperWitnessNode10 : SixUpperUnsat [(6,true), (10,false), (1,false)] :=
  .leaf [
  (9, .score 0), (22, .score 1), (23, .score 2), (8, .score 3), (31, .union 2 8),
  (117, .union 2 9), (31, .union 3 6), (148, .union 4 9), (3, .union 5 6), (347, .union 6 8),
  (31, .union 6 12), (67, .union 6 18), (40, .union 6 20), (124, .union 18 20), (680, .known 31),
  (421, .known 30), (166, .known 29), (132, .known 27), (455, .known 23), (619, .known 15),
  (354, .fixed 1 false), (90, .fixed 10 false), (721, .fixed 6 true)] (by decide +kernel)

private def sixUpperWitnessNode2 : SixUpperUnsat [(10,false), (1,false)] := .split 6 sixUpperWitnessNode3 sixUpperWitnessNode10

private def sixUpperWitnessNode11 : SixUpperUnsat [(10,true), (1,false)] :=
  .leaf [
  (7, .score 0), (22, .score 1), (10, .score 2), (22, .score 3), (129, .union 2 5),
  (57, .union 3 10), (334, .union 4 10), (129, .union 5 8), (3, .union 6 8), (57, .union 9 10),
  (3, .union 10 12), (173, .union 10 18), (52, .union 10 24), (666, .known 31), (462, .known 30),
  (146, .known 29), (395, .known 27), (146, .known 23), (605, .known 15), (382, .fixed 1 false),
  (876, .fixed 10 true)] (by decide +kernel)

private def sixUpperWitnessNode1 : SixUpperUnsat [(1,false)] := .split 10 sixUpperWitnessNode2 sixUpperWitnessNode11

private def sixUpperWitnessNode12 : SixUpperUnsat [(1,true)] :=
  .leaf [
  (11494, .score 0), (91954, .union 1 2), (91954, .union 1 4), (103448, .union 1 6), (91954, .union 1 8),
  (103448, .union 1 10), (103448, .union 1 12), (91954, .union 1 16), (103448, .union 1 18), (103448, .union 1 20),
  (103448, .union 1 24), (126437, .known 31), (114943, .known 29), (114943, .known 27), (114943, .known 23),
  (114943, .known 15), (1068966, .fixed 1 true)] (by decide +kernel)

private def sixUpperWitnessNode0 : SixUpperUnsat [] := .split 1 sixUpperWitnessNode1 sixUpperWitnessNode12
/-- In a six-point upper core with five optional coordinates and all
five optional coatoms, the first four optional scores cannot all be negative. -/
theorem sixUpper_four_not_all_negative (S : Finset ℕ)
    (lim : ∀ a∈S, a<32)
    (closure : ∀ a∈S, ∀ b∈S, a|||b∈S)
    (known : ∀ a∈sixUpperKnown, a∈S) :
    ∃ i : Fin 4, 0 ≤ ∑ a∈S, sixUpperScore i.val a := by
  classical
  by_contra! all
  let v (a : ℕ) : ℤ := if a∈S then 1 else 0
  have bin (a : ℕ) : v a=0 ∨ v a=1 := by
    by_cases h : a∈S
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have urow (a b : ℕ) (_ : a<32) (_ : b<32) : v a+v b-v (a|||b)≤1 := by
    by_cases ha : a∈S <;> by_cases hb : b∈S
    · simp [v,ha,hb,closure a ha b hb]
    · have f : v a=1 := if_pos ha
      have g : v b=0 := if_neg hb
      rcases bin (a|||b) with z|z <;> omega
    · have f : v a=0 := if_neg ha
      have g : v b=1 := if_pos hb
      rcases bin (a|||b) with z|z <;> omega
    · have f : v a=0 := if_neg ha
      have g : v b=0 := if_neg hb
      rcases bin (a|||b) with z|z <;> omega
  have bad (i : Fin 4) : sixUpperEval v (sixUpperScore i.val)≤ -1 := by
    unfold sixUpperEval
    rw [← sum_subset (show S⊆range 32 from fun _ h => mem_range.mpr (lim _ h))
      (fun a _ h => by have q : v a=0 := if_neg h; rw [q,mul_zero])]
    have eq : (∑ a∈S, sixUpperScore i.val a * v a) = ∑ a∈S, sixUpperScore i.val a := by
      apply sum_congr rfl
      intro a ha
      have q : v a=1 := if_pos ha
      rw [q,mul_one]
    rw [eq]
    have e := all i
    omega
  exact sixUpperUnsat_sound sixUpperWitnessNode0
    ⟨v,bin,urow,fun a h => if_pos (known a h),bad,fun _ _ h => (List.not_mem_nil h).elim⟩

#print axioms sixUpper_four_not_all_negative
end UnionClosedBoundary.FiniteMask
