import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
set_option maxHeartbeats 15000000
set_option maxRecDepth 28000

def overlapRank (a : ℕ) : ℕ :=
    (if a.testBit 0 then 1 else 0) + (if a.testBit 1 then 1 else 0) +
    (if a.testBit 2 then 1 else 0) + (if a.testBit 3 then 1 else 0) +
    (if a.testBit 4 then 1 else 0)

def overlapSlope (a : ℕ) : ℤ := 2*(overlapRank a:ℤ)-5
def overlapOffset (a : ℕ) : ℤ := overlapSlope a*(overlapRank a:ℤ) - (5-(overlapRank a:ℤ))
def overlapEval (v : ℕ → ℤ) (w : ℕ → ℤ) : ℤ :=
  ((List.range 32).map fun a => w a*v a).sum

theorem overlapSlope_all (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1) :
    (-4:ℤ)≤overlapEval v overlapSlope := by
  have v_nonneg (a : ℕ) : 0≤v a := by rcases binary a with h|h <;> omega
  have v_le_one (a : ℕ) : v a≤1 := by rcases binary a with h|h <;> omega
  have top_ge : -v 31≤-1 := by omega
  change (-4:ℤ)≤((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))
  have h5 : v 1+v 12-v 13≤1 := huc 1 12 (by decide) (by decide)
  have h8 : v 1+v 18-v 19≤1 := huc 1 18 (by decide) (by decide)
  have h9 : v 1+v 20-v 21≤1 := huc 1 20 (by decide) (by decide)
  have h32 : v 3+v 8-v 11≤1 := huc 3 8 (by decide) (by decide)
  have h52 : v 4+v 10-v 14≤1 := huc 4 10 (by decide) (by decide)
  have h58 : v 4+v 24-v 28≤1 := huc 4 24 (by decide) (by decide)
  have h87 : v 6+v 16-v 22≤1 := huc 6 16 (by decide) (by decide)
  have h153 : v 10+v 24-v 26≤1 := huc 10 24 (by decide) (by decide)
  have h285 : v 0≤v 7 := (stable 0 (by decide)).1
  have h286 : v 0≤v 25 := (stable 0 (by decide)).2
  have h290 : v 2≤v 27 := (stable 2 (by decide)).2
  have h294 : v 4≤v 29 := (stable 4 (by decide)).2
  have h296 : v 5≤v 29 := (stable 5 (by decide)).2
  have h300 : v 8≤v 15 := (stable 8 (by decide)).1
  have h302 : v 9≤v 15 := (stable 9 (by decide)).1
  have h315 : v 16≤v 23 := (stable 16 (by decide)).1
  have h317 : v 17≤v 23 := (stable 17 (by decide)).1
  have h342 := v_le_one 0
  have h369 := v_nonneg 14
  have h393 := v_nonneg 26
  have h397 := v_nonneg 28
  have h401 := v_nonneg 30
  have h405 := top_ge
  have bound : (-2:ℤ)*((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))≤(9:ℤ) := by
    linarith only [h5, h8, h9, h32, h52, h58, h87, h153, h285, h286, h290, h294, h296, h300, h302, h315, h317, h342, h369, h393, h397, h401, h405]
  omega

theorem overlapOffset_all (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1) :
    (0:ℤ)≤overlapEval v overlapOffset := by
  have v_le_one (a : ℕ) : v a≤1 := by rcases binary a with h|h <;> omega
  have top_ge : -v 31≤-1 := by omega
  change (0:ℤ)≤((-5:ℤ)*v 0 + ((-7:ℤ)*v 1 + ((-7:ℤ)*v 2 + ((-5:ℤ)*v 3 + ((-7:ℤ)*v 4 + ((-5:ℤ)*v 5 + ((-5:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-7:ℤ)*v 8 + ((-5:ℤ)*v 9 + ((-5:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-5:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((11:ℤ)*v 15 + ((-7:ℤ)*v 16 + ((-5:ℤ)*v 17 + ((-5:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-5:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((11:ℤ)*v 23 + ((-5:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((11:ℤ)*v 27 + ((1:ℤ)*v 28 + ((11:ℤ)*v 29 + ((11:ℤ)*v 30 + ((25:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))
  have h4 : v 1+v 10-v 11≤1 := huc 1 10 (by decide) (by decide)
  have h5 : v 1+v 12-v 13≤1 := huc 1 12 (by decide) (by decide)
  have h8 : v 1+v 18-v 19≤1 := huc 1 18 (by decide) (by decide)
  have h9 : v 1+v 20-v 21≤1 := huc 1 20 (by decide) (by decide)
  have h19 : v 2+v 12-v 14≤1 := huc 2 12 (by decide) (by decide)
  have h56 : v 4+v 18-v 22≤1 := huc 4 18 (by decide) (by decide)
  have h93 : v 6+v 24-v 30≤1 := huc 6 24 (by decide) (by decide)
  have h124 : v 8+v 20-v 28≤1 := huc 8 20 (by decide) (by decide)
  have h145 : v 10+v 16-v 26≤1 := huc 10 16 (by decide) (by decide)
  have h149 : v 10+v 20-v 30≤1 := huc 10 20 (by decide) (by decide)
  have h176 : v 12+v 18-v 30≤1 := huc 12 18 (by decide) (by decide)
  have h285 : v 0≤v 7 := (stable 0 (by decide)).1
  have h286 : v 0≤v 25 := (stable 0 (by decide)).2
  have h290 : v 2≤v 27 := (stable 2 (by decide)).2
  have h292 : v 3≤v 27 := (stable 3 (by decide)).2
  have h294 : v 4≤v 29 := (stable 4 (by decide)).2
  have h296 : v 5≤v 29 := (stable 5 (by decide)).2
  have h300 : v 8≤v 15 := (stable 8 (by decide)).1
  have h302 : v 9≤v 15 := (stable 9 (by decide)).1
  have h315 : v 16≤v 23 := (stable 16 (by decide)).1
  have h317 : v 17≤v 23 := (stable 17 (by decide)).1
  have h342 := v_le_one 0
  have h344 := v_le_one 1
  have h405 := top_ge
  have bound : (-1:ℤ)*((-5:ℤ)*v 0 + ((-7:ℤ)*v 1 + ((-7:ℤ)*v 2 + ((-5:ℤ)*v 3 + ((-7:ℤ)*v 4 + ((-5:ℤ)*v 5 + ((-5:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-7:ℤ)*v 8 + ((-5:ℤ)*v 9 + ((-5:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-5:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((11:ℤ)*v 15 + ((-7:ℤ)*v 16 + ((-5:ℤ)*v 17 + ((-5:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-5:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((11:ℤ)*v 23 + ((-5:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((11:ℤ)*v 27 + ((1:ℤ)*v 28 + ((11:ℤ)*v 29 + ((11:ℤ)*v 30 + ((25:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))≤(0:ℤ) := by
    linarith only [h4, h5, h8, h9, h19, h56, h93, h124, h145, h149, h176, h285, h286, h290, h292, h294, h296, h300, h302, h315, h317, h342, h344, h405]
  omega

theorem overlapSlope_no_empty (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1) (empty : v 0=0) :
    (0:ℤ)≤overlapEval v overlapSlope := by
  have v_nonneg (a : ℕ) : 0≤v a := by rcases binary a with h|h <;> omega
  have top_ge : -v 31≤-1 := by omega
  have empty_le : v 0≤0 := by omega
  change (0:ℤ)≤((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))
  have h4 : v 1+v 10-v 11≤1 := huc 1 10 (by decide) (by decide)
  have h5 : v 1+v 12-v 13≤1 := huc 1 12 (by decide) (by decide)
  have h8 : v 1+v 18-v 19≤1 := huc 1 18 (by decide) (by decide)
  have h9 : v 1+v 20-v 21≤1 := huc 1 20 (by decide) (by decide)
  have h33 : v 3+v 9-v 11≤1 := huc 3 9 (by decide) (by decide)
  have h38 : v 3+v 16-v 19≤1 := huc 3 16 (by decide) (by decide)
  have h55 : v 4+v 17-v 21≤1 := huc 4 17 (by decide) (by decide)
  have h56 : v 4+v 18-v 22≤1 := huc 4 18 (by decide) (by decide)
  have h63 : v 5+v 8-v 13≤1 := huc 5 8 (by decide) (by decide)
  have h87 : v 6+v 16-v 22≤1 := huc 6 16 (by decide) (by decide)
  have h93 : v 6+v 24-v 30≤1 := huc 6 24 (by decide) (by decide)
  have h143 : v 10+v 12-v 14≤1 := huc 10 12 (by decide) (by decide)
  have h153 : v 10+v 24-v 26≤1 := huc 10 24 (by decide) (by decide)
  have h237 : v 18+v 20-v 22≤1 := huc 18 20 (by decide) (by decide)
  have h287 : v 1≤v 7 := (stable 1 (by decide)).1
  have h288 : v 1≤v 25 := (stable 1 (by decide)).2
  have h290 : v 2≤v 27 := (stable 2 (by decide)).2
  have h294 : v 4≤v 29 := (stable 4 (by decide)).2
  have h296 : v 5≤v 29 := (stable 5 (by decide)).2
  have h300 : v 8≤v 15 := (stable 8 (by decide)).1
  have h302 : v 9≤v 15 := (stable 9 (by decide)).1
  have h315 : v 16≤v 23 := (stable 16 (by decide)).1
  have h317 : v 17≤v 23 := (stable 17 (by decide)).1
  have h367 := v_nonneg 13
  have h369 := v_nonneg 14
  have h379 := v_nonneg 19
  have h393 := v_nonneg 26
  have h397 := v_nonneg 28
  have h401 := v_nonneg 30
  have h405 := top_ge
  have h406 := empty_le
  have bound : (-6:ℤ)*((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))≤(3:ℤ) := by
    linarith only [h4, h5, h8, h9, h33, h38, h55, h56, h63, h87, h93, h143, h153, h237, h287, h288, h290, h294, h296, h300, h302, h315, h317, h367, h369, h379, h393, h397, h401, h405, h406]
  omega

theorem overlapOffset_no_empty (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1) (empty : v 0=0) :
    (5:ℤ)≤overlapEval v overlapOffset := by
  have v_le_one (a : ℕ) : v a≤1 := by rcases binary a with h|h <;> omega
  have top_ge : -v 31≤-1 := by omega
  have empty_le : v 0≤0 := by omega
  change (5:ℤ)≤((-5:ℤ)*v 0 + ((-7:ℤ)*v 1 + ((-7:ℤ)*v 2 + ((-5:ℤ)*v 3 + ((-7:ℤ)*v 4 + ((-5:ℤ)*v 5 + ((-5:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-7:ℤ)*v 8 + ((-5:ℤ)*v 9 + ((-5:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-5:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((11:ℤ)*v 15 + ((-7:ℤ)*v 16 + ((-5:ℤ)*v 17 + ((-5:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-5:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((11:ℤ)*v 23 + ((-5:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((11:ℤ)*v 27 + ((1:ℤ)*v 28 + ((11:ℤ)*v 29 + ((11:ℤ)*v 30 + ((25:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))
  have h4 : v 1+v 10-v 11≤1 := huc 1 10 (by decide) (by decide)
  have h5 : v 1+v 12-v 13≤1 := huc 1 12 (by decide) (by decide)
  have h8 : v 1+v 18-v 19≤1 := huc 1 18 (by decide) (by decide)
  have h9 : v 1+v 20-v 21≤1 := huc 1 20 (by decide) (by decide)
  have h25 : v 2+v 24-v 26≤1 := huc 2 24 (by decide) (by decide)
  have h56 : v 4+v 18-v 22≤1 := huc 4 18 (by decide) (by decide)
  have h81 : v 6+v 8-v 14≤1 := huc 6 8 (by decide) (by decide)
  have h93 : v 6+v 24-v 30≤1 := huc 6 24 (by decide) (by decide)
  have h149 : v 10+v 20-v 30≤1 := huc 10 20 (by decide) (by decide)
  have h174 : v 12+v 16-v 28≤1 := huc 12 16 (by decide) (by decide)
  have h176 : v 12+v 18-v 30≤1 := huc 12 18 (by decide) (by decide)
  have h287 : v 1≤v 7 := (stable 1 (by decide)).1
  have h288 : v 1≤v 25 := (stable 1 (by decide)).2
  have h290 : v 2≤v 27 := (stable 2 (by decide)).2
  have h292 : v 3≤v 27 := (stable 3 (by decide)).2
  have h294 : v 4≤v 29 := (stable 4 (by decide)).2
  have h296 : v 5≤v 29 := (stable 5 (by decide)).2
  have h300 : v 8≤v 15 := (stable 8 (by decide)).1
  have h302 : v 9≤v 15 := (stable 9 (by decide)).1
  have h315 : v 16≤v 23 := (stable 16 (by decide)).1
  have h317 : v 17≤v 23 := (stable 17 (by decide)).1
  have h344 := v_le_one 1
  have h405 := top_ge
  have h406 := empty_le
  have bound : (-1:ℤ)*((-5:ℤ)*v 0 + ((-7:ℤ)*v 1 + ((-7:ℤ)*v 2 + ((-5:ℤ)*v 3 + ((-7:ℤ)*v 4 + ((-5:ℤ)*v 5 + ((-5:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-7:ℤ)*v 8 + ((-5:ℤ)*v 9 + ((-5:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-5:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((11:ℤ)*v 15 + ((-7:ℤ)*v 16 + ((-5:ℤ)*v 17 + ((-5:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-5:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((11:ℤ)*v 23 + ((-5:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((11:ℤ)*v 27 + ((1:ℤ)*v 28 + ((11:ℤ)*v 29 + ((11:ℤ)*v 30 + ((25:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))≤(-5:ℤ) := by
    linarith only [h4, h5, h8, h9, h25, h56, h81, h93, h149, h174, h176, h287, h288, h290, h292, h294, h296, h300, h302, h315, h317, h344, h405, h406]
  omega

theorem overlapSlope_coatoms (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1)
    (coatom : ∀ a, a<32 → overlapRank a=4 → v a=1) :
    (0:ℤ)≤overlapEval v overlapSlope := by
  have v_le_one (a : ℕ) : v a≤1 := by rcases binary a with h|h <;> omega
  have top_ge : -v 31≤-1 := by omega
  have coatom_ge (a : ℕ) (b : a<32) (r : overlapRank a=4) : -v a≤-1 := by have e := coatom a b r; omega
  change (0:ℤ)≤((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))
  have h22 : v 2+v 17-v 19≤1 := huc 2 17 (by decide) (by decide)
  have h23 : v 2+v 20-v 22≤1 := huc 2 20 (by decide) (by decide)
  have h32 : v 3+v 8-v 11≤1 := huc 3 8 (by decide) (by decide)
  have h51 : v 4+v 9-v 13≤1 := huc 4 9 (by decide) (by decide)
  have h69 : v 5+v 16-v 21≤1 := huc 5 16 (by decide) (by decide)
  have h81 : v 6+v 8-v 14≤1 := huc 6 8 (by decide) (by decide)
  have h147 : v 10+v 18-v 26≤1 := huc 10 18 (by decide) (by decide)
  have h174 : v 12+v 16-v 28≤1 := huc 12 16 (by decide) (by decide)
  have h285 : v 0≤v 7 := (stable 0 (by decide)).1
  have h331 : v 24≤v 25 := (stable 24 (by decide)).2
  have h342 := v_le_one 0
  have h344 := v_le_one 1
  have h346 := v_le_one 2
  have h350 := v_le_one 4
  have h358 := v_le_one 8
  have h374 := v_le_one 16
  have h405 := top_ge
  have h406 := coatom_ge 15 (by decide) (by decide)
  have h407 := coatom_ge 23 (by decide) (by decide)
  have h408 := coatom_ge 27 (by decide) (by decide)
  have h409 := coatom_ge 29 (by decide) (by decide)
  have h410 := coatom_ge 30 (by decide) (by decide)
  have bound : (-1:ℤ)*((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))≤(0:ℤ) := by
    linarith only [h22, h23, h32, h51, h69, h81, h147, h174, h285, h331, h342, h344, h346, h350, h358, h374, h405, h406, h407, h408, h409, h410]
  omega

theorem overlapOffset_coatoms (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (_stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1)
    (coatom : ∀ a, a<32 → overlapRank a=4 → v a=1) :
    (0:ℤ)≤overlapEval v overlapOffset := by
  have v_le_one (a : ℕ) : v a≤1 := by rcases binary a with h|h <;> omega
  have top_ge : -v 31≤-1 := by omega
  have coatom_ge (a : ℕ) (b : a<32) (r : overlapRank a=4) : -v a≤-1 := by have e := coatom a b r; omega
  change (0:ℤ)≤((-5:ℤ)*v 0 + ((-7:ℤ)*v 1 + ((-7:ℤ)*v 2 + ((-5:ℤ)*v 3 + ((-7:ℤ)*v 4 + ((-5:ℤ)*v 5 + ((-5:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-7:ℤ)*v 8 + ((-5:ℤ)*v 9 + ((-5:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-5:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((11:ℤ)*v 15 + ((-7:ℤ)*v 16 + ((-5:ℤ)*v 17 + ((-5:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-5:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((11:ℤ)*v 23 + ((-5:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((11:ℤ)*v 27 + ((1:ℤ)*v 28 + ((11:ℤ)*v 29 + ((11:ℤ)*v 30 + ((25:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))
  have h2 : v 1+v 6-v 7≤1 := huc 1 6 (by decide) (by decide)
  have h4 : v 1+v 10-v 11≤1 := huc 1 10 (by decide) (by decide)
  have h8 : v 1+v 18-v 19≤1 := huc 1 18 (by decide) (by decide)
  have h23 : v 2+v 20-v 22≤1 := huc 2 20 (by decide) (by decide)
  have h51 : v 4+v 9-v 13≤1 := huc 4 9 (by decide) (by decide)
  have h69 : v 5+v 16-v 21≤1 := huc 5 16 (by decide) (by decide)
  have h132 : v 9+v 17-v 25≤1 := huc 9 17 (by decide) (by decide)
  have h143 : v 10+v 12-v 14≤1 := huc 10 12 (by decide) (by decide)
  have h147 : v 10+v 18-v 26≤1 := huc 10 18 (by decide) (by decide)
  have h252 : v 20+v 24-v 28≤1 := huc 20 24 (by decide) (by decide)
  have h342 := v_le_one 0
  have h344 := v_le_one 1
  have h346 := v_le_one 2
  have h348 := v_le_one 3
  have h350 := v_le_one 4
  have h352 := v_le_one 5
  have h354 := v_le_one 6
  have h358 := v_le_one 8
  have h360 := v_le_one 9
  have h362 := v_le_one 10
  have h366 := v_le_one 12
  have h374 := v_le_one 16
  have h376 := v_le_one 17
  have h378 := v_le_one 18
  have h382 := v_le_one 20
  have h390 := v_le_one 24
  have h405 := top_ge
  have h406 := coatom_ge 15 (by decide) (by decide)
  have h407 := coatom_ge 23 (by decide) (by decide)
  have h408 := coatom_ge 27 (by decide) (by decide)
  have h409 := coatom_ge 29 (by decide) (by decide)
  have h410 := coatom_ge 30 (by decide) (by decide)
  have bound : (-1:ℤ)*((-5:ℤ)*v 0 + ((-7:ℤ)*v 1 + ((-7:ℤ)*v 2 + ((-5:ℤ)*v 3 + ((-7:ℤ)*v 4 + ((-5:ℤ)*v 5 + ((-5:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-7:ℤ)*v 8 + ((-5:ℤ)*v 9 + ((-5:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-5:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((11:ℤ)*v 15 + ((-7:ℤ)*v 16 + ((-5:ℤ)*v 17 + ((-5:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-5:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((11:ℤ)*v 23 + ((-5:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((11:ℤ)*v 27 + ((1:ℤ)*v 28 + ((11:ℤ)*v 29 + ((11:ℤ)*v 30 + ((25:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))≤(0:ℤ) := by
    linarith only [h2, h4, h8, h23, h51, h69, h132, h143, h147, h252, h342, h344, h346, h348, h350, h352, h354, h358, h360, h362, h366, h374, h376, h378, h382, h390, h405, h406, h407, h408, h409, h410]
  omega

theorem overlapSlope_no_empty_zero (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1) (empty : v 0=0) (pivot : v 2=0) :
    (1:ℤ)≤overlapEval v overlapSlope := by
  have v_nonneg (a : ℕ) : 0≤v a := by rcases binary a with h|h <;> omega
  have top_ge : -v 31≤-1 := by omega
  have empty_le : v 0≤0 := by omega
  have pivot_le : v 2≤0 := by omega
  change (1:ℤ)≤((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))
  have h5 : v 1+v 12-v 13≤1 := huc 1 12 (by decide) (by decide)
  have h55 : v 4+v 17-v 21≤1 := huc 4 17 (by decide) (by decide)
  have h93 : v 6+v 24-v 30≤1 := huc 6 24 (by decide) (by decide)
  have h124 : v 8+v 20-v 28≤1 := huc 8 20 (by decide) (by decide)
  have h287 : v 1≤v 7 := (stable 1 (by decide)).1
  have h288 : v 1≤v 25 := (stable 1 (by decide)).2
  have h292 : v 3≤v 27 := (stable 3 (by decide)).2
  have h294 : v 4≤v 29 := (stable 4 (by decide)).2
  have h296 : v 5≤v 29 := (stable 5 (by decide)).2
  have h300 : v 8≤v 15 := (stable 8 (by decide)).1
  have h302 : v 9≤v 15 := (stable 9 (by decide)).1
  have h305 : v 10≤v 27 := (stable 10 (by decide)).2
  have h315 : v 16≤v 23 := (stable 16 (by decide)).1
  have h320 : v 18≤v 27 := (stable 18 (by decide)).2
  have h363 := v_nonneg 11
  have h369 := v_nonneg 14
  have h379 := v_nonneg 19
  have h385 := v_nonneg 22
  have h393 := v_nonneg 26
  have h401 := v_nonneg 30
  have h405 := top_ge
  have h406 := empty_le
  have h407 := pivot_le
  have bound : (-1:ℤ)*((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))≤(-1:ℤ) := by
    linarith only [h5, h55, h93, h124, h287, h288, h292, h294, h296, h300, h302, h305, h315, h320, h363, h369, h379, h385, h393, h401, h405, h406, h407]
  omega

theorem overlapSlope_no_empty_one (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1) (empty : v 0=0) (pivot : v 2=1) :
    (1:ℤ)≤overlapEval v overlapSlope := by
  have v_nonneg (a : ℕ) : 0≤v a := by rcases binary a with h|h <;> omega
  have v_le_one (a : ℕ) : v a≤1 := by rcases binary a with h|h <;> omega
  have top_ge : -v 31≤-1 := by omega
  have empty_le : v 0≤0 := by omega
  have pivot_ge : -v 2≤-1 := by omega
  change (1:ℤ)≤((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))
  have h9 : v 1+v 20-v 21≤1 := huc 1 20 (by decide) (by decide)
  have h19 : v 2+v 12-v 14≤1 := huc 2 12 (by decide) (by decide)
  have h22 : v 2+v 17-v 19≤1 := huc 2 17 (by decide) (by decide)
  have h25 : v 2+v 24-v 26≤1 := huc 2 24 (by decide) (by decide)
  have h34 : v 3+v 10-v 11≤1 := huc 3 10 (by decide) (by decide)
  have h51 : v 4+v 9-v 13≤1 := huc 4 9 (by decide) (by decide)
  have h87 : v 6+v 16-v 22≤1 := huc 6 16 (by decide) (by decide)
  have h99 : v 7+v 8-v 15≤1 := huc 7 8 (by decide) (by decide)
  have h106 : v 7+v 16-v 23≤1 := huc 7 16 (by decide) (by decide)
  have h108 : v 7+v 18-v 23≤1 := huc 7 18 (by decide) (by decide)
  have h288 : v 1≤v 25 := (stable 1 (by decide)).2
  have h289 : v 2≤v 7 := (stable 2 (by decide)).1
  have h290 : v 2≤v 27 := (stable 2 (by decide)).2
  have h294 : v 4≤v 29 := (stable 4 (by decide)).2
  have h296 : v 5≤v 29 := (stable 5 (by decide)).2
  have h344 := v_le_one 1
  have h397 := v_nonneg 28
  have h401 := v_nonneg 30
  have h405 := top_ge
  have h406 := empty_le
  have h407 := pivot_ge
  have bound : (-1:ℤ)*((-5:ℤ)*v 0 + ((-3:ℤ)*v 1 + ((-3:ℤ)*v 2 + ((-1:ℤ)*v 3 + ((-3:ℤ)*v 4 + ((-1:ℤ)*v 5 + ((-1:ℤ)*v 6 + ((1:ℤ)*v 7 + ((-3:ℤ)*v 8 + ((-1:ℤ)*v 9 + ((-1:ℤ)*v 10 + ((1:ℤ)*v 11 + ((-1:ℤ)*v 12 + ((1:ℤ)*v 13 + ((1:ℤ)*v 14 + ((3:ℤ)*v 15 + ((-3:ℤ)*v 16 + ((-1:ℤ)*v 17 + ((-1:ℤ)*v 18 + ((1:ℤ)*v 19 + ((-1:ℤ)*v 20 + ((1:ℤ)*v 21 + ((1:ℤ)*v 22 + ((3:ℤ)*v 23 + ((-1:ℤ)*v 24 + ((1:ℤ)*v 25 + ((1:ℤ)*v 26 + ((3:ℤ)*v 27 + ((1:ℤ)*v 28 + ((3:ℤ)*v 29 + ((3:ℤ)*v 30 + ((5:ℤ)*v 31 + 0))))))))))))))))))))))))))))))))≤(-1:ℤ) := by
    linarith only [h9, h19, h22, h25, h34, h51, h87, h99, h106, h108, h288, h289, h290, h294, h296, h344, h397, h401, h405, h406, h407]
  omega


/-- Without the empty pattern the union-closed stabilized family has a
strictly positive slope. Splitting one valuation coordinate suffices. -/
theorem overlapSlope_no_empty_strict (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1) (empty : v 0=0) : 1≤overlapEval v overlapSlope := by
  rcases binary 2 with h|h
  · exact overlapSlope_no_empty_zero v binary huc stable top empty h
  · exact overlapSlope_no_empty_one v binary huc stable top empty h

#print axioms overlapSlope_no_empty_strict
#print axioms overlapSlope_all
#print axioms overlapOffset_all
#print axioms overlapSlope_no_empty
#print axioms overlapOffset_no_empty
#print axioms overlapSlope_coatoms
#print axioms overlapOffset_coatoms
#print axioms overlapSlope_no_empty_zero
#print axioms overlapSlope_no_empty_one
end UnionClosedBoundary
