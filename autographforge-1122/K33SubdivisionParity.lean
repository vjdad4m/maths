import PathCrossingParity
import PortablePrisms
import Mathlib.Tactic.FinCases

/-! The polygonal K₃,₃ obstruction, proved by summing horizontal
crossing parity over the eighteen pairs of independent abstract edges. -/
namespace ParitySegments
open PlanarCertificates SimpleGraph CubicAttachment

set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

variable {V : Type*}

structure K33Subdivision (G : SimpleGraph V) where
  left : Fin 3→V
  right : Fin 3→V
  right_inj : Function.Injective right
  link : Fin 3→Fin 3→List V
  head_link : ∀ i j,(link i j).head?=some (left i)
  tail_link : ∀ i j,(link i j).getLast?=some (right j)
  adj_link : ∀ i j,∀ e∈segments (link i j),G.Adj e.1 e.2
  independent_links : ∀ i j k l,i≠k → j≠l →
    ∀ e∈segments (link i j),∀ f∈segments (link k l),
    e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2

theorem K33Subdivision.no_drawing [Fintype V] {G : SimpleGraph V}
    (X : K33Subdivision G) (plane : PlanarTheorem.HasIndependentEdgeDrawing G) : False := by
  have n : 3≤Fintype.card V := by
    simpa using Fintype.card_le_of_injective X.right X.right_inj
  obtain ⟨p,inj,no⟩ := drawing_distinct_x G n plane
  have onePair (i j k l : Fin 3) (ik : i≠k) (jl : j≠l) :=
    independent_paths G p inj no (X.link i j) (X.link k l)
      (X.head_link i j) (X.tail_link i j) (X.head_link k l) (X.tail_link k l)
      (X.adj_link i j) (X.adj_link k l) (X.independent_links i j k l ik jl)
  have h0 := onePair 0 0 1 1 (by decide) (by decide)
  have h1 := onePair 0 0 1 2 (by decide) (by decide)
  have h2 := onePair 0 0 2 1 (by decide) (by decide)
  have h3 := onePair 0 0 2 2 (by decide) (by decide)
  have h4 := onePair 0 1 1 0 (by decide) (by decide)
  have h5 := onePair 0 1 1 2 (by decide) (by decide)
  have h6 := onePair 0 1 2 0 (by decide) (by decide)
  have h7 := onePair 0 1 2 2 (by decide) (by decide)
  have h8 := onePair 0 2 1 0 (by decide) (by decide)
  have h9 := onePair 0 2 1 1 (by decide) (by decide)
  have h10 := onePair 0 2 2 0 (by decide) (by decide)
  have h11 := onePair 0 2 2 1 (by decide) (by decide)
  have h12 := onePair 1 0 2 1 (by decide) (by decide)
  have h13 := onePair 1 0 2 2 (by decide) (by decide)
  have h14 := onePair 1 1 2 0 (by decide) (by decide)
  have h15 := onePair 1 1 2 2 (by decide) (by decide)
  have h16 := onePair 1 2 2 0 (by decide) (by decide)
  have h17 := onePair 1 2 2 1 (by decide) (by decide)
  have r0 := order_swap (p (X.right 0)) (p (X.right 1))
    (fun z=>(by decide : (0:Fin 3)≠1) (X.right_inj (inj z)))
  have r1 := order_swap (p (X.right 0)) (p (X.right 2))
    (fun z=>(by decide : (0:Fin 3)≠2) (X.right_inj (inj z)))
  have r2 := order_swap (p (X.right 1)) (p (X.right 2))
    (fun z=>(by decide : (1:Fin 3)≠2) (X.right_inj (inj z)))
  have allPairs :
      ((pathTerm p (X.link 0 0) (X.left 1)) + (pathTerm p (X.link 0 0) (X.right 1)) + ((pathTerm p (X.link 1 1) (X.left 0)) + (pathTerm p (X.link 1 1) (X.right 0))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 0))) + (orderTerm (p (X.right 1)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 0 0) (X.left 1)) + (pathTerm p (X.link 0 0) (X.right 2)) + ((pathTerm p (X.link 1 2) (X.left 0)) + (pathTerm p (X.link 1 2) (X.right 0))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 0))) + (orderTerm (p (X.right 2)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 0 0) (X.left 2)) + (pathTerm p (X.link 0 0) (X.right 1)) + ((pathTerm p (X.link 2 1) (X.left 0)) + (pathTerm p (X.link 2 1) (X.right 0))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.right 1)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 0 0) (X.left 2)) + (pathTerm p (X.link 0 0) (X.right 2)) + ((pathTerm p (X.link 2 2) (X.left 0)) + (pathTerm p (X.link 2 2) (X.right 0))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.right 2)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 0 1) (X.left 1)) + (pathTerm p (X.link 0 1) (X.right 0)) + ((pathTerm p (X.link 1 0) (X.left 0)) + (pathTerm p (X.link 1 0) (X.right 1))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 1))) + (orderTerm (p (X.right 0)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 0 1) (X.left 1)) + (pathTerm p (X.link 0 1) (X.right 2)) + ((pathTerm p (X.link 1 2) (X.left 0)) + (pathTerm p (X.link 1 2) (X.right 1))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 1))) + (orderTerm (p (X.right 2)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 0 1) (X.left 2)) + (pathTerm p (X.link 0 1) (X.right 0)) + ((pathTerm p (X.link 2 0) (X.left 0)) + (pathTerm p (X.link 2 0) (X.right 1))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.right 0)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 0 1) (X.left 2)) + (pathTerm p (X.link 0 1) (X.right 2)) + ((pathTerm p (X.link 2 2) (X.left 0)) + (pathTerm p (X.link 2 2) (X.right 1))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.right 2)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 0 2) (X.left 1)) + (pathTerm p (X.link 0 2) (X.right 0)) + ((pathTerm p (X.link 1 0) (X.left 0)) + (pathTerm p (X.link 1 0) (X.right 2))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 2))) + (orderTerm (p (X.right 0)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 0 2) (X.left 1)) + (pathTerm p (X.link 0 2) (X.right 1)) + ((pathTerm p (X.link 1 1) (X.left 0)) + (pathTerm p (X.link 1 1) (X.right 2))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 2))) + (orderTerm (p (X.right 1)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 0 2) (X.left 2)) + (pathTerm p (X.link 0 2) (X.right 0)) + ((pathTerm p (X.link 2 0) (X.left 0)) + (pathTerm p (X.link 2 0) (X.right 2))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.right 0)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 0 2) (X.left 2)) + (pathTerm p (X.link 0 2) (X.right 1)) + ((pathTerm p (X.link 2 1) (X.left 0)) + (pathTerm p (X.link 2 1) (X.right 2))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.right 1)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 1 0) (X.left 2)) + (pathTerm p (X.link 1 0) (X.right 1)) + ((pathTerm p (X.link 2 1) (X.left 1)) + (pathTerm p (X.link 2 1) (X.right 0))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 1)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.right 1)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 1 0) (X.left 2)) + (pathTerm p (X.link 1 0) (X.right 2)) + ((pathTerm p (X.link 2 2) (X.left 1)) + (pathTerm p (X.link 2 2) (X.right 0))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 2)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.right 2)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 1 1) (X.left 2)) + (pathTerm p (X.link 1 1) (X.right 0)) + ((pathTerm p (X.link 2 0) (X.left 1)) + (pathTerm p (X.link 2 0) (X.right 1))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 0)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.right 0)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 1 1) (X.left 2)) + (pathTerm p (X.link 1 1) (X.right 2)) + ((pathTerm p (X.link 2 2) (X.left 1)) + (pathTerm p (X.link 2 2) (X.right 1))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 2)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.right 2)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 1 2) (X.left 2)) + (pathTerm p (X.link 1 2) (X.right 0)) + ((pathTerm p (X.link 2 0) (X.left 1)) + (pathTerm p (X.link 2 0) (X.right 2))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 0)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.right 0)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 1 2) (X.left 2)) + (pathTerm p (X.link 1 2) (X.right 1)) + ((pathTerm p (X.link 2 1) (X.left 1)) + (pathTerm p (X.link 2 1) (X.right 2))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 1)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.right 1)) (p (X.right 2))))))=0 := by
    simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,add_zero]
  have grouped :
      ((pathTerm p (X.link 0 0) (X.left 1)) + (pathTerm p (X.link 0 0) (X.right 1)) + ((pathTerm p (X.link 1 1) (X.left 0)) + (pathTerm p (X.link 1 1) (X.right 0))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 0))) + (orderTerm (p (X.right 1)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 0 0) (X.left 1)) + (pathTerm p (X.link 0 0) (X.right 2)) + ((pathTerm p (X.link 1 2) (X.left 0)) + (pathTerm p (X.link 1 2) (X.right 0))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 0))) + (orderTerm (p (X.right 2)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 0 0) (X.left 2)) + (pathTerm p (X.link 0 0) (X.right 1)) + ((pathTerm p (X.link 2 1) (X.left 0)) + (pathTerm p (X.link 2 1) (X.right 0))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.right 1)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 0 0) (X.left 2)) + (pathTerm p (X.link 0 0) (X.right 2)) + ((pathTerm p (X.link 2 2) (X.left 0)) + (pathTerm p (X.link 2 2) (X.right 0))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.right 2)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 0 1) (X.left 1)) + (pathTerm p (X.link 0 1) (X.right 0)) + ((pathTerm p (X.link 1 0) (X.left 0)) + (pathTerm p (X.link 1 0) (X.right 1))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 1))) + (orderTerm (p (X.right 0)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 0 1) (X.left 1)) + (pathTerm p (X.link 0 1) (X.right 2)) + ((pathTerm p (X.link 1 2) (X.left 0)) + (pathTerm p (X.link 1 2) (X.right 1))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 1))) + (orderTerm (p (X.right 2)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 0 1) (X.left 2)) + (pathTerm p (X.link 0 1) (X.right 0)) + ((pathTerm p (X.link 2 0) (X.left 0)) + (pathTerm p (X.link 2 0) (X.right 1))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.right 0)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 0 1) (X.left 2)) + (pathTerm p (X.link 0 1) (X.right 2)) + ((pathTerm p (X.link 2 2) (X.left 0)) + (pathTerm p (X.link 2 2) (X.right 1))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.right 2)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 0 2) (X.left 1)) + (pathTerm p (X.link 0 2) (X.right 0)) + ((pathTerm p (X.link 1 0) (X.left 0)) + (pathTerm p (X.link 1 0) (X.right 2))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 2))) + (orderTerm (p (X.right 0)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 0 2) (X.left 1)) + (pathTerm p (X.link 0 2) (X.right 1)) + ((pathTerm p (X.link 1 1) (X.left 0)) + (pathTerm p (X.link 1 1) (X.right 2))) + (((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) + ((orderTerm (p (X.left 1)) (p (X.right 2))) + (orderTerm (p (X.right 1)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 0 2) (X.left 2)) + (pathTerm p (X.link 0 2) (X.right 0)) + ((pathTerm p (X.link 2 0) (X.left 0)) + (pathTerm p (X.link 2 0) (X.right 2))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.right 0)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 0 2) (X.left 2)) + (pathTerm p (X.link 0 2) (X.right 1)) + ((pathTerm p (X.link 2 1) (X.left 0)) + (pathTerm p (X.link 2 1) (X.right 2))) + (((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) + ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.right 1)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 1 0) (X.left 2)) + (pathTerm p (X.link 1 0) (X.right 1)) + ((pathTerm p (X.link 2 1) (X.left 1)) + (pathTerm p (X.link 2 1) (X.right 0))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 1)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.right 1)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 1 0) (X.left 2)) + (pathTerm p (X.link 1 0) (X.right 2)) + ((pathTerm p (X.link 2 2) (X.left 1)) + (pathTerm p (X.link 2 2) (X.right 0))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 2)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.right 2)) (p (X.right 0)))))) +
      ((pathTerm p (X.link 1 1) (X.left 2)) + (pathTerm p (X.link 1 1) (X.right 0)) + ((pathTerm p (X.link 2 0) (X.left 1)) + (pathTerm p (X.link 2 0) (X.right 1))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 0)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.right 0)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 1 1) (X.left 2)) + (pathTerm p (X.link 1 1) (X.right 2)) + ((pathTerm p (X.link 2 2) (X.left 1)) + (pathTerm p (X.link 2 2) (X.right 1))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 2)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.right 2)) (p (X.right 1)))))) +
      ((pathTerm p (X.link 1 2) (X.left 2)) + (pathTerm p (X.link 1 2) (X.right 0)) + ((pathTerm p (X.link 2 0) (X.left 1)) + (pathTerm p (X.link 2 0) (X.right 2))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 0)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.right 0)) (p (X.right 2)))))) +
      ((pathTerm p (X.link 1 2) (X.left 2)) + (pathTerm p (X.link 1 2) (X.right 1)) + ((pathTerm p (X.link 2 1) (X.left 1)) + (pathTerm p (X.link 2 1) (X.right 2))) + (((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.right 1)) (p (X.left 1)))) + ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.right 1)) (p (X.right 2))))))=
      ((pathTerm p (X.link 0 0) (X.left 1)) + (pathTerm p (X.link 0 0) (X.left 1))) +
      ((pathTerm p (X.link 0 0) (X.left 2)) + (pathTerm p (X.link 0 0) (X.left 2))) +
      ((pathTerm p (X.link 0 0) (X.right 1)) + (pathTerm p (X.link 0 0) (X.right 1))) +
      ((pathTerm p (X.link 0 0) (X.right 2)) + (pathTerm p (X.link 0 0) (X.right 2))) +
      ((pathTerm p (X.link 0 1) (X.left 1)) + (pathTerm p (X.link 0 1) (X.left 1))) +
      ((pathTerm p (X.link 0 1) (X.left 2)) + (pathTerm p (X.link 0 1) (X.left 2))) +
      ((pathTerm p (X.link 0 1) (X.right 0)) + (pathTerm p (X.link 0 1) (X.right 0))) +
      ((pathTerm p (X.link 0 1) (X.right 2)) + (pathTerm p (X.link 0 1) (X.right 2))) +
      ((pathTerm p (X.link 0 2) (X.left 1)) + (pathTerm p (X.link 0 2) (X.left 1))) +
      ((pathTerm p (X.link 0 2) (X.left 2)) + (pathTerm p (X.link 0 2) (X.left 2))) +
      ((pathTerm p (X.link 0 2) (X.right 0)) + (pathTerm p (X.link 0 2) (X.right 0))) +
      ((pathTerm p (X.link 0 2) (X.right 1)) + (pathTerm p (X.link 0 2) (X.right 1))) +
      ((pathTerm p (X.link 1 0) (X.left 0)) + (pathTerm p (X.link 1 0) (X.left 0))) +
      ((pathTerm p (X.link 1 0) (X.left 2)) + (pathTerm p (X.link 1 0) (X.left 2))) +
      ((pathTerm p (X.link 1 0) (X.right 1)) + (pathTerm p (X.link 1 0) (X.right 1))) +
      ((pathTerm p (X.link 1 0) (X.right 2)) + (pathTerm p (X.link 1 0) (X.right 2))) +
      ((pathTerm p (X.link 1 1) (X.left 0)) + (pathTerm p (X.link 1 1) (X.left 0))) +
      ((pathTerm p (X.link 1 1) (X.left 2)) + (pathTerm p (X.link 1 1) (X.left 2))) +
      ((pathTerm p (X.link 1 1) (X.right 0)) + (pathTerm p (X.link 1 1) (X.right 0))) +
      ((pathTerm p (X.link 1 1) (X.right 2)) + (pathTerm p (X.link 1 1) (X.right 2))) +
      ((pathTerm p (X.link 1 2) (X.left 0)) + (pathTerm p (X.link 1 2) (X.left 0))) +
      ((pathTerm p (X.link 1 2) (X.left 2)) + (pathTerm p (X.link 1 2) (X.left 2))) +
      ((pathTerm p (X.link 1 2) (X.right 0)) + (pathTerm p (X.link 1 2) (X.right 0))) +
      ((pathTerm p (X.link 1 2) (X.right 1)) + (pathTerm p (X.link 1 2) (X.right 1))) +
      ((pathTerm p (X.link 2 0) (X.left 0)) + (pathTerm p (X.link 2 0) (X.left 0))) +
      ((pathTerm p (X.link 2 0) (X.left 1)) + (pathTerm p (X.link 2 0) (X.left 1))) +
      ((pathTerm p (X.link 2 0) (X.right 1)) + (pathTerm p (X.link 2 0) (X.right 1))) +
      ((pathTerm p (X.link 2 0) (X.right 2)) + (pathTerm p (X.link 2 0) (X.right 2))) +
      ((pathTerm p (X.link 2 1) (X.left 0)) + (pathTerm p (X.link 2 1) (X.left 0))) +
      ((pathTerm p (X.link 2 1) (X.left 1)) + (pathTerm p (X.link 2 1) (X.left 1))) +
      ((pathTerm p (X.link 2 1) (X.right 0)) + (pathTerm p (X.link 2 1) (X.right 0))) +
      ((pathTerm p (X.link 2 1) (X.right 2)) + (pathTerm p (X.link 2 1) (X.right 2))) +
      ((pathTerm p (X.link 2 2) (X.left 0)) + (pathTerm p (X.link 2 2) (X.left 0))) +
      ((pathTerm p (X.link 2 2) (X.left 1)) + (pathTerm p (X.link 2 2) (X.left 1))) +
      ((pathTerm p (X.link 2 2) (X.right 0)) + (pathTerm p (X.link 2 2) (X.right 0))) +
      ((pathTerm p (X.link 2 2) (X.right 1)) + (pathTerm p (X.link 2 2) (X.right 1))) +
      ((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.left 1)) (p (X.left 0)))) +
      ((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.left 1)) (p (X.left 0)))) +
      ((orderTerm (p (X.left 1)) (p (X.left 0))) + (orderTerm (p (X.left 1)) (p (X.left 0)))) +
      ((orderTerm (p (X.left 1)) (p (X.right 0))) + (orderTerm (p (X.left 1)) (p (X.right 0)))) +
      ((orderTerm (p (X.left 1)) (p (X.right 1))) + (orderTerm (p (X.left 1)) (p (X.right 1)))) +
      ((orderTerm (p (X.left 1)) (p (X.right 2))) + (orderTerm (p (X.left 1)) (p (X.right 2)))) +
      ((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.left 2)) (p (X.left 0)))) +
      ((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.left 2)) (p (X.left 0)))) +
      ((orderTerm (p (X.left 2)) (p (X.left 0))) + (orderTerm (p (X.left 2)) (p (X.left 0)))) +
      ((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.left 2)) (p (X.left 1)))) +
      ((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.left 2)) (p (X.left 1)))) +
      ((orderTerm (p (X.left 2)) (p (X.left 1))) + (orderTerm (p (X.left 2)) (p (X.left 1)))) +
      ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.left 2)) (p (X.right 0)))) +
      ((orderTerm (p (X.left 2)) (p (X.right 0))) + (orderTerm (p (X.left 2)) (p (X.right 0)))) +
      ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.left 2)) (p (X.right 1)))) +
      ((orderTerm (p (X.left 2)) (p (X.right 1))) + (orderTerm (p (X.left 2)) (p (X.right 1)))) +
      ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.left 2)) (p (X.right 2)))) +
      ((orderTerm (p (X.left 2)) (p (X.right 2))) + (orderTerm (p (X.left 2)) (p (X.right 2)))) +
      ((orderTerm (p (X.right 0)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) +
      ((orderTerm (p (X.right 0)) (p (X.left 0))) + (orderTerm (p (X.right 0)) (p (X.left 0)))) +
      ((orderTerm (p (X.right 0)) (p (X.left 1))) + (orderTerm (p (X.right 0)) (p (X.left 1)))) +
      ((orderTerm (p (X.right 0)) (p (X.right 1))) + (orderTerm (p (X.right 0)) (p (X.right 1)))) +
      ((orderTerm (p (X.right 0)) (p (X.right 2))) + (orderTerm (p (X.right 0)) (p (X.right 2)))) +
      ((orderTerm (p (X.right 1)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) +
      ((orderTerm (p (X.right 1)) (p (X.left 0))) + (orderTerm (p (X.right 1)) (p (X.left 0)))) +
      ((orderTerm (p (X.right 1)) (p (X.left 1))) + (orderTerm (p (X.right 1)) (p (X.left 1)))) +
      ((orderTerm (p (X.right 1)) (p (X.right 0))) + (orderTerm (p (X.right 1)) (p (X.right 0)))) +
      ((orderTerm (p (X.right 1)) (p (X.right 2))) + (orderTerm (p (X.right 1)) (p (X.right 2)))) +
      ((orderTerm (p (X.right 2)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) +
      ((orderTerm (p (X.right 2)) (p (X.left 0))) + (orderTerm (p (X.right 2)) (p (X.left 0)))) +
      ((orderTerm (p (X.right 2)) (p (X.left 1))) + (orderTerm (p (X.right 2)) (p (X.left 1)))) +
      ((orderTerm (p (X.right 2)) (p (X.right 0))) + (orderTerm (p (X.right 2)) (p (X.right 0)))) +
      ((orderTerm (p (X.right 2)) (p (X.right 1))) + (orderTerm (p (X.right 2)) (p (X.right 1)))) +
      ((orderTerm (p (X.right 0)) (p (X.right 1))) + (orderTerm (p (X.right 1)) (p (X.right 0)))) +
      ((orderTerm (p (X.right 0)) (p (X.right 2))) + (orderTerm (p (X.right 2)) (p (X.right 0)))) +
      ((orderTerm (p (X.right 1)) (p (X.right 2))) + (orderTerm (p (X.right 2)) (p (X.right 1)))) := by
    ac_rfl
  rw [grouped] at allPairs
  simp only [dup,zero_add,add_zero,r0,r1,r2] at allPairs
  exact (by decide : (1:F)+1+1≠0) allPairs

private def smallLeft : Fin 3→Fin 7 := ![0,1,2]
private def smallRight : Fin 3→Fin 7 := ![3,4,5]
private def smallLink : Fin 3→Fin 3→List (Fin 7) :=
  ![![[0,6,3],[0,4],[0,5]],![[1,3],[1,4],[1,5]],![[2,3],[2,4],[2,5]]]

private theorem smallAdj : ∀ i j,∀ e∈segments (smallLink i j),
    Prisms.p0.bit e.1 e.2=true := by decide

def p0Subdivision : K33Subdivision Prisms.p0.G where
  left := smallLeft
  right := smallRight
  right_inj := by
    have H : ∀ i : Fin 3,(smallRight i).val=i.val+3 := by decide
    intro i j h
    have e : (smallRight i).val=(smallRight j).val := congrArg Fin.val h
    exact Fin.ext (by rw [H,H] at e; omega)
  link := smallLink
  head_link := by decide
  tail_link := by decide
  adj_link i j e he := smallAdj i j e he
  independent_links := by decide

theorem subdivided_basic_K33_nonplanar (h : PlanarTheorem.HasIndependentEdgeDrawing Prisms.p0.G) : False :=
  p0Subdivision.no_drawing h

#print axioms K33Subdivision.no_drawing
#print axioms subdivided_basic_K33_nonplanar
end ParitySegments
