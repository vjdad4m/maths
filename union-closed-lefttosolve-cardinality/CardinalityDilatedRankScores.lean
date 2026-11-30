import CardinalityCentralRankForcing

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem central_upper_trace_ordinary_score
    (T : Finset V) (J : Finset (Finset V)) (sub : J⊆T.powerset)
    (upper : ∀ A∈J,∀ B⊆T,T.card<2*B.card→A⊆B→B∈J) :
    0≤∑ A∈J,gateImbalance T A := by
  classical
  let q := ∑ A∈J,gateImbalance T A
  let w := ∑ A∈J,memberBlockScore T A
  let r := w.natAbs+1
  have h := central_upper_trace_rank_score T J r sub upper
  unfold framedGateScore at h
  rw [sum_add_distrib,←mul_sum] at h
  change 0≤w+(r:ℤ)*q at h
  change 0≤q
  by_contra! neg
  have qm : q≤(-1:ℤ) := by omega
  have h' := Int.mul_le_mul_of_nonneg_left qm (show (0:ℤ)≤(r:ℤ) by omega)
  have wr : w<(r:ℤ) := by dsimp [r]; omega
  omega

/-- With the same upper closure, the aggregate ordinary balance
remains nonnegative after conditioning on any one point being
present. The conditioned cube keeps the present point's +1 term. -/
theorem central_upper_trace_conditioned_gate
    (T : Finset V) (J : Finset (Finset V)) (sub : J⊆T.powerset)
    (upper : ∀ A∈J,∀ B⊆T,T.card<2*B.card→A⊆B→B∈J)
    (x : V) (xT : x∈T) :
    0≤∑ A∈J.filter (fun A => x∈A),gateImbalance T A := by
  classical
  let E := T.erase x
  let K := J.filter (fun A => x∈A)
  let L := K.image (fun A => A.erase x)
  have less (A : Finset V) (a : A∈K) : A.erase x⊆E :=
    erase_subset_erase x (mem_powerset.mp (sub (mem_filter.mp a).1))
  have lSub : L⊆E.powerset := by
    intro A a
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    exact mem_powerset.mpr (less B b)
  have lTop (A : Finset V) (a : A∈L) (B : Finset V) (bE : B⊆E)
      (high : E.card<2*B.card) (ab : A⊆B) : B∈L := by
    obtain ⟨C,c,rfl⟩ := mem_image.mp a
    have cx := (mem_filter.mp c).2
    have nx : x∉B := fun h => notMem_erase x T (bE h)
    have hT := card_erase_add_one xT
    have hB := card_insert_of_notMem nx
    have cg : C⊆insert x B := by
      intro z zC
      by_cases zx : z=x
      · exact mem_insert.mpr (Or.inl zx)
      · exact mem_insert.mpr (Or.inr (ab (mem_erase.mpr ⟨zx,zC⟩)))
    have incT : insert x B⊆T := insert_subset xT (bE.trans (erase_subset _ _))
    have rise : T.card<2*(insert x B).card := by change (T.erase x).card<2*B.card at high; omega
    have q := upper C (mem_filter.mp c).1 (insert x B) incT rise cg
    exact mem_image.mpr ⟨insert x B,mem_filter.mpr ⟨q,mem_insert_self _ _⟩,
      by simp [nx]⟩
  have inj : Set.InjOn (fun A : Finset V => A.erase x) (↑K : Set (Finset V)) := by
    intro A a B b eq
    have e := congrArg (insert x) eq
    simpa only [insert_erase (mem_filter.mp a).2,insert_erase (mem_filter.mp b).2] using e
  have scoreInc (A : Finset V) (a : A∈K) :
      gateImbalance T A=gateImbalance E (A.erase x)+1 := by
    have aT := mem_powerset.mp (sub (mem_filter.mp a).1)
    have cA := card_erase_add_one (mem_filter.mp a).2
    have cT := card_erase_add_one xT
    simp only [gateImbalance,inter_eq_left.mpr aT,inter_eq_left.mpr (less A a),E]
    omega
  change 0≤∑ A∈K,gateImbalance T A
  rw [sum_congr rfl scoreInc,sum_add_distrib,←sum_image inj]
  exact add_nonneg (central_upper_trace_ordinary_score E L lSub lTop) (sum_nonneg (fun _ _ => by decide))

/-- Each point may contribute any additional nonnegative amount
to the size of sets containing it. Stable central upper ranks
still force nonnegative total weighted score. -/
theorem central_upper_dilated_rank_score
    (T : Finset V) (J : Finset (Finset V)) (r : ℕ) (extra : V→ℕ)
    (sub : J⊆T.powerset)
    (upper : ∀ A∈J,∀ B⊆T,T.card<2*B.card→A⊆B→B∈J) :
    0≤∑ A∈J,(framedGateScore T r A+
      gateImbalance T A*(∑ x∈A,(extra x:ℤ))) := by
  classical
  rw [sum_add_distrib]
  apply add_nonneg (central_upper_trace_rank_score T J r sub upper)
  have e :
      (∑ A∈J,gateImbalance T A*(∑ x∈A,(extra x:ℤ))) =
        ∑ x∈T,(extra x:ℤ)*(∑ A∈J.filter (fun A => x∈A),gateImbalance T A) := by
    calc
      _ = ∑ A∈J,∑ x∈T,if x∈A then (extra x:ℤ)*gateImbalance T A else 0 := by
        apply sum_congr rfl
        intro A a
        have eq : T.filter (fun x => x∈A)=A := by
          ext x
          exact ⟨fun h => (mem_filter.mp h).2,
            fun h => mem_filter.mpr ⟨mem_powerset.mp (sub a) h,h⟩⟩
        rw [←sum_filter,eq,mul_sum]
        apply sum_congr rfl
        intro x _
        exact mul_comm _ _
      _ = ∑ x∈T,∑ A∈J,if x∈A then (extra x:ℤ)*gateImbalance T A else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x _
        rw [←sum_filter,mul_sum]
  rw [e]
  exact sum_nonneg (fun x xT => mul_nonneg (Int.natCast_nonneg _)
    (central_upper_trace_conditioned_gate T J sub upper x xT))

#print axioms central_upper_trace_conditioned_gate
#print axioms central_upper_dilated_rank_score
end UnionClosedBoundary
