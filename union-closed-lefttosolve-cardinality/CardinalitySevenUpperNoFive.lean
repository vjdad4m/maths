import CardinalitySevenUpperLP

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

inductive SevenUpperUnsat : List (ℕ×Bool) → Type
  | leaf {S} (L : SevenUpperCombo) (check : sevenUpperPass S L) : SevenUpperUnsat S
  | split {S} (a : ℕ) (off : SevenUpperUnsat ((a,false)::S))
      (on : SevenUpperUnsat ((a,true)::S)) : SevenUpperUnsat S

private theorem sevenUpperUnsat_sound {S} (P : SevenUpperUnsat S) : SevenUpperModel S → False := by
  induction P with
  | leaf combo valid =>
    intro M
    exact sevenUpper_check_sound combo valid M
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

private def sevenUpperWitnessNode4 : SevenUpperUnsat [(49,false), (1,false), (16,false), (8,false)] :=
  .leaf [
  (3483, .score 0), (6174, .score 1), (6174, .score 2), (6174, .score 3), (3483, .score 4),
  (19313, .union 2 9), (18680, .union 2 12), (21054, .union 2 20), (39101, .union 2 24), (39734, .union 3 4),
  (11714, .union 3 10), (6965, .union 3 20), (633, .union 3 24), (39734, .union 4 9), (18680, .union 4 24),
  (58414, .union 5 18), (633, .union 5 24), (18680, .union 6 20), (633, .union 10 18), (6332, .union 10 20),
  (99414, .union 17 32), (6016, .union 19 21), (6016, .union 20 25), (151654, .union 33 48), (38626, .union 34 36),
  (26595, .union 34 37), (19471, .union 34 44), (26595, .union 34 56), (19313, .union 35 37), (26595, .union 35 40),
  (19313, .union 35 41), (26595, .union 36 41), (19471, .union 36 42), (7282, .union 36 50), (19313, .union 36 56),
  (19313, .union 37 41), (58097, .union 38 40), (26595, .union 40 52), (38626, .union 50 52), (19313, .union 50 56),
  (280355, .known 63), (181732, .known 62), (125218, .known 61), (125218, .known 59), (125218, .known 55),
  (181732, .known 47), (254868, .known 31), (98148, .fixed 8 false), (133133, .fixed 16 false), (133133, .fixed 1 false),
  (362039, .fixed 49 false)] (by decide +kernel)

private def sevenUpperWitnessNode6 : SevenUpperUnsat [(52,false), (49,true), (1,false), (16,false), (8,false)] :=
  .leaf [
  (6133, .score 0), (6510, .score 1), (4667, .score 2), (6163, .score 3), (3219, .score 4),
  (30168, .union 2 5), (31101, .union 2 12), (11010, .union 2 17), (29932, .union 2 24), (23883, .union 3 4),
  (29099, .union 4 9), (23445, .union 4 10), (4507, .union 4 18), (45242, .union 4 48), (21365, .union 5 18),
  (23406, .union 6 17), (22473, .union 6 24), (19994, .union 12 18), (18426, .union 17 18), (20409, .union 17 24),
  (1901, .union 18 21), (1405, .union 18 28), (95248, .union 20 32), (50217, .union 33 38), (33910, .union 33 42),
  (10511, .union 33 44), (26900, .union 33 50), (11763, .union 34 37), (26034, .union 34 40), (31199, .union 34 41),
  (45618, .union 34 44), (1270, .union 34 49), (25288, .union 35 40), (16916, .union 36 42), (120011, .union 36 48),
  (6607, .union 36 50), (44862, .union 37 40), (24917, .union 40 49), (6300, .union 49 50), (2945, .union 49 56),
  (35024, .union 50 56), (293616, .known 63), (138122, .known 62), (130207, .known 61), (168917, .known 59),
  (137510, .known 55), (199323, .known 47), (266924, .known 31), (106733, .fixed 8 false), (144999, .fixed 16 false),
  (107112, .fixed 1 false), (366670, .fixed 52 false)] (by decide +kernel)

private def sevenUpperWitnessNode13 : SevenUpperUnsat [(5,false), (2,false), (9,false), (6,false), (3,false), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] :=
  .leaf [
  (5063, .score 0), (10301, .score 1), (10301, .score 2), (11579, .score 3), (13649, .score 4),
  (21737, .union 7 17), (28217, .union 10 12), (2824, .union 10 17), (47900, .union 10 18), (38004, .union 12 17),
  (12719, .union 12 20), (35180, .union 17 20), (28720, .union 17 24), (2994, .union 34 41), (86073, .union 34 44),
  (42313, .union 34 49), (50457, .union 34 52), (29157, .union 34 56), (2994, .union 37 41), (16437, .union 38 40),
  (91373, .union 38 52), (50893, .union 40 50), (166123, .union 40 52), (66606, .union 41 48), (86073, .union 42 48),
  (42313, .union 49 52), (559826, .known 63), (402607, .known 62), (292614, .known 61), (292614, .known 59),
  (265763, .known 55), (222306, .known 47), (508932, .known 31), (205719, .fixed 8 false), (178817, .fixed 16 false),
  (290432, .fixed 1 false), (299372, .fixed 52 true), (222341, .fixed 4 false), (176686, .fixed 3 false), (98120, .fixed 6 false),
  (157507, .fixed 9 false), (222341, .fixed 2 false), (176686, .fixed 5 false)] (by decide +kernel)

private def sevenUpperWitnessNode14 : SevenUpperUnsat [(5,true), (2,false), (9,false), (6,false), (3,false), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] :=
  .leaf [
  (9, .score 0), (3, .score 1), (9, .score 2), (8, .score 3), (9, .score 4),
  (137, .union 5 10), (2, .union 5 11), (48, .union 5 12), (36, .union 5 17), (123, .union 5 18),
  (34, .union 5 20), (48, .union 5 24), (18, .union 5 34), (113, .union 5 40), (61, .union 5 48),
  (20, .union 34 52), (18, .union 35 49), (32, .union 36 49), (38, .union 37 49), (2, .union 38 42),
  (59, .union 40 49), (11, .union 40 52), (54, .union 41 48), (2, .union 42 48), (52, .union 44 48),
  (52, .union 52 56), (419, .known 63), (194, .known 62), (316, .known 61), (191, .known 59),
  (211, .known 55), (191, .known 47), (381, .known 31), (161, .fixed 8 false), (149, .fixed 16 false),
  (151, .fixed 1 false), (109, .fixed 49 true), (47, .fixed 52 true), (149, .fixed 4 false), (125, .fixed 3 false),
  (123, .fixed 6 false), (50, .fixed 9 false), (227, .fixed 2 false), (585, .fixed 5 true)] (by decide +kernel)

private def sevenUpperWitnessNode12 : SevenUpperUnsat [(2,false), (9,false), (6,false), (3,false), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] := .split 5 sevenUpperWitnessNode13 sevenUpperWitnessNode14

private def sevenUpperWitnessNode15 : SevenUpperUnsat [(2,true), (9,false), (6,false), (3,false), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] :=
  .leaf [
  (972, .score 0), (8258, .score 1), (3361, .score 2), (1040, .score 3), (3803, .score 4),
  (57142, .union 2 5), (72428, .union 2 12), (65563, .union 2 13), (67852, .union 2 17), (32006, .union 2 20),
  (18595, .union 2 21), (66827, .union 2 24), (58059, .union 2 25), (17433, .union 2 28), (40626, .union 2 36),
  (64890, .union 2 37), (1162, .union 2 40), (20783, .union 2 41), (66189, .union 2 44), (48130, .union 2 48),
  (73276, .union 2 49), (118682, .union 2 52), (74575, .union 2 56), (14124, .union 5 14), (3207, .union 5 19),
  (1019, .union 12 26), (191764, .known 63), (153929, .known 62), (918, .known 61), (103744, .known 59),
  (152494, .known 55), (94475, .known 47), (174331, .known 31), (108513, .fixed 8 false), (72597, .fixed 16 false),
  (109402, .fixed 1 false), (83571, .fixed 52 true), (78335, .fixed 4 false), (1025, .fixed 3 false), (109294, .fixed 9 false),
  (949536, .fixed 2 true)] (by decide +kernel)

private def sevenUpperWitnessNode11 : SevenUpperUnsat [(9,false), (6,false), (3,false), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] := .split 2 sevenUpperWitnessNode12 sevenUpperWitnessNode15

private def sevenUpperWitnessNode16 : SevenUpperUnsat [(9,true), (6,false), (3,false), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] :=
  .leaf [
  (6809, .score 0), (4643, .score 1), (2053, .score 2), (7901, .score 3), (2929, .score 4),
  (109990, .union 2 9), (61751, .union 5 9), (4211, .union 9 12), (48618, .union 9 17), (81107, .union 9 18),
  (119954, .union 9 20), (10849, .union 9 21), (32230, .union 9 24), (118598, .union 9 34), (58457, .union 9 36),
  (15788, .union 9 44), (91791, .union 9 49), (6517, .union 10 22), (41153, .union 12 22), (7724, .union 21 22),
  (13245, .union 33 38), (31058, .union 33 40), (5763, .union 33 42), (29881, .union 33 50), (6441, .union 34 56),
  (1432, .union 36 56), (909, .union 37 40), (34002, .union 38 44), (44197, .union 40 50), (267692, .known 63),
  (100368, .known 62), (145852, .known 61), (200238, .known 59), (77425, .known 55), (181851, .known 47),
  (243357, .known 31), (67630, .fixed 8 false), (132275, .fixed 16 false), (81833, .fixed 1 false), (38313, .fixed 49 true),
  (143657, .fixed 4 false), (22904, .fixed 3 false), (94241, .fixed 6 false), (779317, .fixed 9 true)] (by decide +kernel)

private def sevenUpperWitnessNode10 : SevenUpperUnsat [(6,false), (3,false), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] := .split 9 sevenUpperWitnessNode11 sevenUpperWitnessNode16

private def sevenUpperWitnessNode17 : SevenUpperUnsat [(6,true), (3,false), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] :=
  .leaf [
  (3, .score 0), (8, .score 1), (6, .score 2), (3, .score 3), (3, .score 4),
  (59, .union 2 25), (48, .union 5 6), (99, .union 6 9), (21, .union 6 10), (47, .union 6 12),
  (1, .union 6 13), (99, .union 6 17), (21, .union 6 18), (47, .union 6 20), (1, .union 6 21),
  (98, .union 6 24), (98, .union 6 33), (36, .union 6 34), (99, .union 6 40), (99, .union 6 48),
  (10, .union 34 41), (9, .union 34 49), (12, .union 34 56), (24, .union 35 48), (22, .union 40 50),
  (1, .union 40 52), (22, .union 41 42), (261, .known 63), (175, .known 62), (65, .known 61),
  (101, .known 59), (173, .known 55), (173, .known 47), (237, .known 31), (126, .fixed 8 false),
  (126, .fixed 16 false), (127, .fixed 1 false), (82, .fixed 4 false), (22, .fixed 3 false), (846, .fixed 6 true)] (by decide +kernel)

private def sevenUpperWitnessNode9 : SevenUpperUnsat [(3,false), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] := .split 6 sevenUpperWitnessNode10 sevenUpperWitnessNode17

private def sevenUpperWitnessNode18 : SevenUpperUnsat [(3,true), (4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] :=
  .leaf [
  (6, .score 0), (8, .score 1), (3, .score 2), (3, .score 3), (3, .score 4),
  (58, .union 2 28), (47, .union 3 5), (21, .union 3 6), (47, .union 3 9), (21, .union 3 10),
  (97, .union 3 12), (1, .union 3 13), (47, .union 3 17), (21, .union 3 18), (97, .union 3 20),
  (1, .union 3 21), (97, .union 3 24), (1, .union 3 25), (35, .union 3 32), (45, .union 3 36),
  (51, .union 3 37), (64, .union 3 40), (96, .union 3 49), (32, .union 34 41), (11, .union 34 44),
  (11, .union 34 52), (11, .union 34 56), (22, .union 38 40), (22, .union 42 48), (22, .union 50 52),
  (255, .known 63), (100, .known 62), (63, .known 61), (170, .known 59), (170, .known 55),
  (170, .known 47), (232, .known 31), (124, .fixed 8 false), (124, .fixed 16 false), (80, .fixed 1 false),
  (45, .fixed 49 true), (124, .fixed 4 false), (817, .fixed 3 true)] (by decide +kernel)

private def sevenUpperWitnessNode8 : SevenUpperUnsat [(4,false), (52,true), (49,true), (1,false), (16,false), (8,false)] := .split 3 sevenUpperWitnessNode9 sevenUpperWitnessNode18

private def sevenUpperWitnessNode19 : SevenUpperUnsat [(4,true), (52,true), (49,true), (1,false), (16,false), (8,false)] :=
  .leaf [
  (1770, .score 0), (2374, .score 1), (7021, .score 2), (1770, .score 3), (1887, .score 4),
  (22353, .union 2 4), (19334, .union 2 13), (15603, .union 2 17), (15603, .union 2 24), (56414, .union 3 4),
  (65477, .union 4 9), (56414, .union 4 10), (32855, .union 4 11), (48125, .union 4 17), (54665, .union 4 18),
  (46476, .union 4 19), (48125, .union 4 24), (41144, .union 4 25), (46476, .union 4 26), (16050, .union 4 33),
  (27296, .union 4 34), (62948, .union 4 35), (17025, .union 4 40), (52443, .union 4 41), (62948, .union 4 42),
  (54659, .union 4 49), (60965, .union 4 50), (54659, .union 4 56), (975, .union 33 38), (975, .union 34 44),
  (5173, .union 34 52), (163049, .known 63), (111053, .known 62), (98366, .known 61), (780, .known 59),
  (111053, .known 55), (108605, .known 47), (148227, .known 31), (80747, .fixed 8 false), (79231, .fixed 16 false),
  (80747, .fixed 1 false), (23205, .fixed 52 true), (915033, .fixed 4 true)] (by decide +kernel)

private def sevenUpperWitnessNode7 : SevenUpperUnsat [(52,true), (49,true), (1,false), (16,false), (8,false)] := .split 4 sevenUpperWitnessNode8 sevenUpperWitnessNode19

private def sevenUpperWitnessNode5 : SevenUpperUnsat [(49,true), (1,false), (16,false), (8,false)] := .split 52 sevenUpperWitnessNode6 sevenUpperWitnessNode7

private def sevenUpperWitnessNode3 : SevenUpperUnsat [(1,false), (16,false), (8,false)] := .split 49 sevenUpperWitnessNode4 sevenUpperWitnessNode5

private def sevenUpperWitnessNode20 : SevenUpperUnsat [(1,true), (16,false), (8,false)] :=
  .leaf [
  (5208, .score 0), (36458, .union 1 2), (36458, .union 1 4), (41667, .union 1 6), (41667, .union 1 10),
  (41667, .union 1 12), (46875, .union 1 14), (41667, .union 1 18), (41667, .union 1 20), (46875, .union 1 22),
  (41667, .union 1 24), (46875, .union 1 26), (46875, .union 1 28), (36458, .union 1 32), (41667, .union 1 34),
  (41667, .union 1 36), (46875, .union 1 38), (41667, .union 1 40), (46875, .union 1 42), (46875, .union 1 44),
  (41667, .union 1 48), (46875, .union 1 50), (46875, .union 1 52), (46875, .union 1 56), (57292, .known 63),
  (52083, .known 61), (52083, .known 59), (52083, .known 55), (52083, .known 47), (52083, .known 31),
  (36458, .fixed 8 false), (36458, .fixed 16 false), (1026042, .fixed 1 true)] (by decide +kernel)

private def sevenUpperWitnessNode2 : SevenUpperUnsat [(16,false), (8,false)] := .split 1 sevenUpperWitnessNode3 sevenUpperWitnessNode20

private def sevenUpperWitnessNode21 : SevenUpperUnsat [(16,true), (8,false)] :=
  .leaf [
  (5, .score 4), (35, .union 1 16), (35, .union 2 16), (40, .union 3 16), (35, .union 4 16),
  (40, .union 5 16), (40, .union 6 16), (45, .union 7 16), (40, .union 9 16), (40, .union 10 16),
  (45, .union 11 16), (40, .union 12 16), (45, .union 13 16), (45, .union 14 16), (35, .union 16 32),
  (40, .union 16 33), (40, .union 16 34), (45, .union 16 35), (40, .union 16 36), (45, .union 16 37),
  (45, .union 16 38), (40, .union 16 40), (45, .union 16 41), (45, .union 16 42), (45, .union 16 44),
  (55, .known 63), (50, .known 62), (50, .known 61), (50, .known 59), (50, .known 55),
  (50, .known 31), (35, .fixed 8 false), (1025, .fixed 16 true)] (by decide +kernel)

private def sevenUpperWitnessNode1 : SevenUpperUnsat [(8,false)] := .split 16 sevenUpperWitnessNode2 sevenUpperWitnessNode21

private def sevenUpperWitnessNode22 : SevenUpperUnsat [(8,true)] :=
  .leaf [
  (4854, .score 3), (33981, .union 1 8), (33981, .union 2 8), (38835, .union 3 8), (33981, .union 4 8),
  (38835, .union 5 8), (38835, .union 6 8), (43689, .union 7 8), (33981, .union 8 16), (38835, .union 8 17),
  (38835, .union 8 18), (43689, .union 8 19), (38835, .union 8 20), (43689, .union 8 21), (43689, .union 8 22),
  (33981, .union 8 32), (38835, .union 8 33), (38835, .union 8 34), (43689, .union 8 35), (38835, .union 8 36),
  (43689, .union 8 37), (43689, .union 8 38), (38835, .union 8 48), (43689, .union 8 49), (43689, .union 8 50),
  (43689, .union 8 52), (53398, .known 63), (48544, .known 62), (48544, .known 61), (48544, .known 59),
  (48544, .known 47), (48544, .known 31), (1024272, .fixed 8 true)] (by decide +kernel)

private def sevenUpperWitnessNode0 : SevenUpperUnsat [] := .split 8 sevenUpperWitnessNode1 sevenUpperWitnessNode22
/-- In a five-point upper core with six optional coordinates and all
six optional coatoms, the first five optional scores cannot all be negative. -/
theorem sevenUpper_five_not_all_negative (S : Finset ℕ)
    (lim : ∀ a∈S, a<64)
    (closure : ∀ a∈S, ∀ b∈S, a|||b∈S)
    (known : ∀ a∈sevenUpperKnown, a∈S) :
    ∃ i : Fin 5, 0 ≤ ∑ a∈S, sevenUpperScore i.val a := by
  classical
  by_contra! all
  let v (a : ℕ) : ℤ := if a∈S then 1 else 0
  have bin (a : ℕ) : v a=0 ∨ v a=1 := by
    by_cases h : a∈S
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have urow (a b : ℕ) (_ : a<64) (_ : b<64) : v a+v b-v (a|||b)≤1 := by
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
  have bad (i : Fin 5) : sevenUpperEval v (sevenUpperScore i.val)≤ -1 := by
    unfold sevenUpperEval
    rw [← sum_subset (show S⊆range 64 from fun _ h => mem_range.mpr (lim _ h))
      (fun a _ h => by have q : v a=0 := if_neg h; rw [q,mul_zero])]
    have eq : (∑ a∈S, sevenUpperScore i.val a * v a) = ∑ a∈S, sevenUpperScore i.val a := by
      apply sum_congr rfl
      intro a ha
      have q : v a=1 := if_pos ha
      rw [q,mul_one]
    rw [eq]
    have e := all i
    omega
  exact sevenUpperUnsat_sound sevenUpperWitnessNode0
    ⟨v,bin,urow,fun a h => if_pos (known a h),bad,fun _ _ h => (List.not_mem_nil h).elim⟩

#print axioms sevenUpper_five_not_all_negative
end UnionClosedBoundary.FiniteMask
