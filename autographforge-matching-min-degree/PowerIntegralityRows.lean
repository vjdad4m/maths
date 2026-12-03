import PowerPositiveConsequences
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace PowerIntegralityRows
open SimpleGraph
open AutoGraphPowerBurning (power)
open scoped ENat
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem row5504 [Nonempty V] (h : 2*power G = G.maxDegree) : ¬G.IsRegularOfDegree 3 := by
  intro c
  rw [c.maxDegree_eq] at h
  omega

theorem row5505 [Nonempty V] (h : 3*power G = 2*G.chromaticNumber.toNat) :
    ¬G.IsBipartite := by
  intro b
  have p := PowerPositiveConsequences.power_pos G
  have ch : G.chromaticNumber ≤ 2 := b.chromaticNumber_le
  have bound : G.chromaticNumber.toNat ≤ 2 := by
    have := ENat.toNat_le_toNat ch (by decide : (2:ℕ∞) ≠ ⊤)
    exact this
  omega

theorem row5506 (h : 3*power G = 2*G.chromaticNumber.toNat) :
    ¬G.IsTree := by
  intro t
  let : Nonempty V := t.connected.nonempty
  exact row5505 G h t.isBipartite

#print axioms row5504
#print axioms row5505
#print axioms row5506
end PowerIntegralityRows
