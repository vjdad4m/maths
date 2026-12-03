import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

/-! The integer-level argument from the repository’s row 33 proof, independently
replayed on the current toolchain without the older concrete graph definitions. -/
namespace CliqueTailBurningModel
open Finset SimpleGraph
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

/-- Published ball-cover definition from the row 66 formalization. -/
def Burns {U : Type*} (G : SimpleGraph U) (k : ℕ) : Prop :=
  ∃ source : Fin k → U, ∀ v, ∃ t : Fin k, ∃ p : G.Walk (source t) v,
    p.length ≤ k - 1 - t.val

noncomputable def burning {U : Type*} (G : SimpleGraph U) : ℕ := sInf {k | Burns G k}

noncomputable def degreesDesc {U : Type*} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj] :=
  (univ.val.map (fun v => G.degree v)).sort (· ≥ ·)

noncomputable def slater {U : Type*} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj] :=
  sInf {t | Fintype.card U ≤ t + ((degreesDesc G).take t).sum}

private theorem sum_widths (k : ℕ) : (∑ i : Fin k, (2 * (k-1-i.val)+1)) = k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,Nat.succ_sub_one,Nat.sub_zero]
    have shift (i : Fin k) : k - (i.val+1) = k-1-i.val := by omega
    simp_rw [shift,ih]
    simp [Nat.succ_mul,Nat.mul_succ]
    omega

/-- A radius-r source reaches at most 2r+1 different integer levels. -/
theorem height_bound {U : Type*} {G : SimpleGraph U} (h : U → ℕ)
    (edge : ∀ {x y}, G.Adj x y → h x ≤ h y + 1)
    {N : ℕ} (hits : ∀ i < N, ∃ v, h v = i) {k : ℕ} (burns : Burns G k) : N ≤ k*k := by
  obtain ⟨src,covers⟩ := burns
  have along {x y} (p : G.Walk x y) : h x ≤ h y+p.length ∧ h y ≤ h x+p.length := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have fw := edge e
      have bw := edge e.symm
      simp only [Walk.length_cons]
      omega
  let rad (i : Fin k) := k-1-i.val
  let interval (i : Fin k) := Icc (h (src i) - rad i) (h (src i) + rad i)
  have sub : range N ⊆ univ.biUnion interval := by
    intro l hl
    obtain ⟨v,rfl⟩ := hits l (mem_range.mp hl)
    obtain ⟨i,p,dist⟩ := covers v
    have bound := along p
    apply mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
    apply mem_Icc.mpr
    dsimp [rad]
    omega
  have cap (i : Fin k) : (interval i).card ≤ 2*rad i+1 := by
    simp only [interval,Nat.card_Icc]
    omega
  calc N = (range N).card := (card_range _).symm
       _ ≤ (univ.biUnion interval).card := card_le_card sub
       _ ≤ ∑ i : Fin k, (interval i).card := card_biUnion_le
       _ ≤ ∑ i : Fin k, (2*rad i+1) := sum_le_sum (fun i _ => cap i)
       _ = k*k := sum_widths k


#print axioms height_bound
end CliqueTailBurningModel
