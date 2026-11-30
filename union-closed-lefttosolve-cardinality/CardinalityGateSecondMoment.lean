import CardinalityCompletionBudget
import Mathlib.Algebra.Order.Ring.Int

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Number of hits minus misses on the chosen gate set. -/
def gateImbalance (G A : Finset V) : ℤ := 2*((A∩G).card:ℤ)-(G.card:ℤ)

private theorem score_cardinality_imbalance (G A : Finset V) :
    2 * memberBlockScore G A =
      (2*(A.card:ℤ)+1)*gateImbalance G A-(G.card:ℤ) := by
  rw [memberBlockScore_formula,gateImbalance]
  ring

/-- On each fiber, the gate-aggregate weighted score is an ordinary
imbalance term plus its second moment, with the full anchor supplying
a bonus for every non-gate point. -/
theorem gate_fiber_second_moment
    (F : Finset (Finset V)) (T G B : Finset V) (gT : G⊆T)
    (tF : T∈F) (cl : ∀ A∈F,∀ D∈F,A∪D∈F)
    (small : ∀ A∈F, A∩T⊆G ∨ T⊆A)
    (b : B∈F.image (fun A => A∪T)) :
    let S := completionFiber F T B
    let r := (B\T).card
    2*(∑ A∈S,memberBlockScore G A) =
      (2*(r:ℤ)+(G.card:ℤ)+1)*(∑ A∈S,gateImbalance G A) +
      (∑ A∈S,(gateImbalance G A)^2) - (G.card:ℤ)*(S.card:ℤ) +
      2*(G.card:ℤ)*((T.card:ℤ)-(G.card:ℤ)) := by
  classical
  dsimp only
  let S := completionFiber F T B
  let R := B\T
  obtain ⟨D,dF,de⟩ := mem_image.mp b
  have tB : T⊆B := de ▸ subset_union_right
  have bF : B∈F := de ▸ cl D dF T tF
  have bS : B∈S := mem_filter.mpr ⟨bF,union_eq_left.mpr tB⟩
  let c : ℤ := 2*(R.card:ℤ)+(G.card:ℤ)+1
  let f (A : Finset V) : ℤ := c*gateImbalance G A+(gateImbalance G A)^2-(G.card:ℤ)
  let bonus : ℤ := 2*(G.card:ℤ)*((T.card:ℤ)-(G.card:ℤ))
  have entry (A : Finset V) (aS : A∈S) :
      2 * memberBlockScore G A = f A + (if A=B then bonus else 0) := by
    obtain ⟨aF,eq⟩ := mem_filter.mp aS
    have rA : A\T=R := by
      ext x
      simp only [R,←eq,mem_sdiff,mem_union]
      tauto
    have sumCard : A.card = R.card+(A∩T).card := by
      rw [←rA,card_sdiff_add_card_inter]
    rw [score_cardinality_imbalance,sumCard,Nat.cast_add]
    by_cases e : A=B
    · subst A
      simp [f,bonus,c]
      rw [inter_eq_right.mpr tB,gateImbalance,inter_eq_right.mpr (gT.trans tB)]
      ring
    · have s := (small A aF).resolve_right (fun sub => e ((union_eq_left.mpr sub).symm.trans eq))
      have ag : A∩T=A∩G := by
        ext x
        exact ⟨fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,s h⟩,
          fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,gT (mem_inter.mp h).2⟩⟩
      simp only [e,if_false,add_zero,f,c]
      rw [ag,gateImbalance]
      ring
  change 2*(∑ A∈S,memberBlockScore G A) =
    c*(∑ A∈S,gateImbalance G A)+(∑ A∈S,(gateImbalance G A)^2)-
      (G.card:ℤ)*(S.card:ℤ)+bonus
  rw [mul_sum]
  calc
    _ = (∑ A∈S,(f A + (if A=B then bonus else 0))) := sum_congr rfl entry
    _ = _ := by
      rw [sum_add_distrib,sum_ite_eq',if_pos bS]
      unfold f
      rw [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      ring

/-- No pointwise majority assumption is needed: ordinary nonnegative
imbalance and a second-moment budget in each fiber guarantee a weighted
witness among the gates, at arbitrary ambient order. -/
theorem cardinalityWeighted_gate_second_moment
    (F : Finset (Finset V)) (T G : Finset V) (gT : G⊆T) (gN : G.Nonempty)
    (tF : T∈F) (cl : ∀ A∈F,∀ D∈F,A∪D∈F)
    (small : ∀ A∈F, A∩T⊆G ∨ T⊆A)
    (ordinary : ∀ B∈F.image (fun A => A∪T),
      0≤∑ A∈completionFiber F T B,gateImbalance G A)
    (moment : ∀ B∈F.image (fun A => A∪T),
      (G.card:ℤ)*((completionFiber F T B).card:ℤ) ≤
        (∑ A∈completionFiber F T B,(gateImbalance G A)^2) +
         2*(G.card:ℤ)*((T.card:ℤ)-(G.card:ℤ))) :
    ∃ x∈G,0≤score F x := by
  classical
  have total : 0≤∑ x∈G,score F x := by
    rw [show (∑ x∈G,score F x)=
        ∑ B∈F.image (fun A => A∪T),∑ A∈completionFiber F T B,memberBlockScore G A by
      unfold score
      rw [sum_comm]
      change (∑ A∈F,memberBlockScore G A)=_
      symm
      exact sum_fiberwise_of_maps_to (fun _ a => mem_image_of_mem _ a) _]
    apply sum_nonneg
    intro B b
    have eq := gate_fiber_second_moment F T G B gT tF cl small b
    dsimp only at eq
    have n := Int.mul_nonneg
      (show (0:ℤ)≤2*((B\T).card:ℤ)+(G.card:ℤ)+1 by omega) (ordinary B b)
    have m := moment B b
    omega
  by_contra! none
  exact (not_lt_of_ge total) (sum_neg (fun x xg => none x xg) gN)

/-- Even without knowing the rank distribution, the full trace
alone supplies enough second moment when a fiber is sufficiently small. -/
theorem cardinalityWeighted_gate_ordinary_small_fibers
    (F : Finset (Finset V)) (T G : Finset V) (gT : G⊆T) (gN : G.Nonempty)
    (tF : T∈F) (cl : ∀ A∈F,∀ D∈F,A∪D∈F)
    (small : ∀ A∈F, A∩T⊆G ∨ T⊆A)
    (ordinary : ∀ B∈F.image (fun A => A∪T),
      0≤∑ A∈completionFiber F T B,gateImbalance G A)
    (count : ∀ B∈F.image (fun A => A∪T),
      (completionFiber F T B).card+G.card≤2*T.card) :
    ∃ x∈G,0≤score F x := by
  refine cardinalityWeighted_gate_second_moment F T G gT gN tF cl small ordinary ?_
  intro B b
  classical
  obtain ⟨D,dF,de⟩ := mem_image.mp b
  have tB : T⊆B := de ▸ subset_union_right
  have bF : B∈F := de ▸ cl D dF T tF
  let S := completionFiber F T B
  have bS : B∈S := mem_filter.mpr ⟨bF,union_eq_left.mpr tB⟩
  have top : gateImbalance G B=(G.card:ℤ) := by
    rw [gateImbalance,inter_eq_right.mpr (gT.trans tB)]
    ring
  have mass : (G.card:ℤ)^2≤∑ A∈S,(gateImbalance G A)^2 := by
    rw [←sum_erase_add S (fun A => (gateImbalance G A)^2) bS,top]
    have pos : 0≤∑ A∈S.erase B,(gateImbalance G A)^2 :=
      sum_nonneg (fun A _ => sq_nonneg (gateImbalance G A))
    omega
  have c := count B b
  change S.card+G.card≤2*T.card at c
  have n := Int.mul_le_mul_of_nonneg_left
    (show (S.card:ℤ)+(G.card:ℤ)≤2*(T.card:ℤ) by omega) (Int.natCast_nonneg G.card)
  change (G.card:ℤ)*(S.card:ℤ)≤(∑ A∈S,(gateImbalance G A)^2)+
    2*(G.card:ℤ)*((T.card:ℤ)-(G.card:ℤ))
  ring_nf at n mass ⊢
  omega

#print axioms gate_fiber_second_moment
#print axioms cardinalityWeighted_gate_second_moment
#print axioms cardinalityWeighted_gate_ordinary_small_fibers
end UnionClosedBoundary
