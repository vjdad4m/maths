import CardinalityRankDensity
import CardinalityFullCubeScore

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem sum_by_cube_ranks
    (T : Finset V) (J : Finset (Finset V)) (sub : J⊆T.powerset) (u : ℕ→ℤ) :
    (∑ A∈J,u A.card)=
      ∑ a∈range (T.card+1),(((T.powersetCard a).filter (·∈J)).card:ℤ)*u a := by
  classical
  have toRank : ∀ A∈J,A.card∈range (T.card+1) := fun A a =>
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (sub a))))
  rw [←sum_fiberwise_of_maps_to toRank (fun A => u A.card)]
  apply sum_congr rfl
  intro a _
  have eq : J.filter (fun A => A.card=a)=(T.powersetCard a).filter (·∈J) := by
    ext A
    constructor
    · intro a'
      obtain ⟨j,h⟩ := mem_filter.mp a'
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨mem_powerset.mp (sub j),h⟩,j⟩
    · intro a'
      obtain ⟨j,h⟩ := mem_filter.mp a'
      exact mem_filter.mpr ⟨h,(mem_powersetCard.mp j).2⟩
  rw [sum_congr rfl (fun A a => congrArg u ((mem_filter.mp a).2)),sum_const,nsmul_eq_mul,eq]

private theorem balanced_rank_transfer
    (U L : Finset ℕ) (c d w v : ℕ→ℤ)
    (lc : ∀ a∈L,0≤c a) (uv : ∀ b∈U,0≤v b)
    (lw : ∀ a∈L,0≤w a) (uw : ∀ b∈U,0≤d b)
    (du : ∀ a∈L,d a≤c a)
    (cross : ∀ a∈L,∀ b∈U,d a*c b≤d b*c a)
    (zero : (∑ a∈L,w a*c a)=∑ b∈U,v b*c b) :
    (∑ a∈L,w a*d a)≤∑ b∈U,v b*d b := by
  have all (a : ℕ) (ha : a∈L) (b : ℕ) (hb : b∈U) :
      (w a*d a)*(v b*c b) ≤ (v b*d b)*(w a*c a) := by
    have e := Int.mul_le_mul_of_nonneg_left (cross a ha b hb)
      (mul_nonneg (lw a ha) (uv b hb))
    calc
      _ = (w a*v b)*(d a*c b) := by ring
      _ ≤ (w a*v b)*(d b*c a) := e
      _ = _ := by ring
  have multiplied :
      (∑ a∈L,w a*d a)*(∑ b∈U,v b*c b)≤
        (∑ b∈U,v b*d b)*(∑ a∈L,w a*c a) := by
    simp only [sum_mul,mul_sum]
    rw [sum_comm (s:=U) (t:=L)]
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    exact all a ha b hb
  rw [←zero] at multiplied
  have p0 : 0≤∑ a∈L,w a*c a := sum_nonneg (fun a ha => mul_nonneg (lw a ha) (lc a ha))
  rcases eq_or_lt_of_le p0 with pz|pp
  · have low : (∑ a∈L,w a*d a)≤0 := by
      rw [pz]
      exact sum_le_sum (fun a ha => Int.mul_le_mul_of_nonneg_left (du a ha) (lw a ha))
    have hi : 0≤∑ a∈U,v a*d a := sum_nonneg (fun a h => mul_nonneg (uv a h) (uw a h))
    exact low.trans hi
  · exact Int.le_of_mul_le_mul_right multiplied pp

private theorem balanced_rank_transfer_strict
    (U L : Finset ℕ) (c d w v : ℕ→ℤ)
    (lc : ∀ a∈L,0≤c a) (uv : ∀ b∈U,0≤v b)
    (lw : ∀ a∈L,0≤w a)
    (cross : ∀ a∈L,∀ b∈U,d a*c b≤d b*c a)
    (zero : (∑ a∈L,w a*c a)=∑ b∈U,v b*c b)
    (proper : ∃ a∈L,∃ b∈U,0<w a ∧ 0<v b ∧ d a*c b<d b*c a) :
    (∑ a∈L,w a*d a)<∑ b∈U,v b*d b := by
  have all (a : ℕ) (ha : a∈L) (b : ℕ) (hb : b∈U) :
      (w a*d a)*(v b*c b) ≤ (v b*d b)*(w a*c a) := by
    have e := Int.mul_le_mul_of_nonneg_left (cross a ha b hb)
      (mul_nonneg (lw a ha) (uv b hb))
    calc
      _ = (w a*v b)*(d a*c b) := by ring
      _ ≤ (w a*v b)*(d b*c a) := e
      _ = _ := by ring
  obtain ⟨a,ha,b,hb,wa,vb,q⟩ := proper
  have strict : (w a*d a)*(v b*c b) < (v b*d b)*(w a*c a) := by
    have z := mul_lt_mul_of_pos_left q (mul_pos wa vb)
    calc
      _ = (w a*v b)*(d a*c b) := by ring
      _ < (w a*v b)*(d b*c a) := z
      _ = _ := by ring
  have multiplied :
      (∑ a∈L,w a*d a)*(∑ b∈U,v b*c b)<
        (∑ b∈U,v b*d b)*(∑ a∈L,w a*c a) := by
    simp only [sum_mul,mul_sum]
    rw [sum_comm (s:=U) (t:=L)]
    apply sum_lt_sum
    · intro i hi
      exact sum_le_sum (fun j hj => all i hi j hj)
    · exact ⟨a,ha,sum_lt_sum (fun j hj => all a ha j hj) ⟨b,hb,strict⟩⟩
  rw [←zero] at multiplied
  have p0 : 0≤∑ a∈L,w a*c a := sum_nonneg (fun a ha => mul_nonneg (lw a ha) (lc a ha))
  by_contra! h
  exact multiplied.not_ge (Int.mul_le_mul_of_nonneg_right h p0)

/-- Trace stability above the middle of the Boolean lattice forces
nonnegative aggregate for every fixed exterior size. No assumption
is needed on the permitted moves at or below the middle. -/
private theorem central_upper_trace_balances
    (T : Finset V) (J : Finset (Finset V)) (r : ℕ)
    (sub : J⊆T.powerset)
    (upper : ∀ A∈J,∀ B⊆T,T.card<2*B.card→A⊆B→B∈J) :
    (0≤∑ A∈J,framedGateScore T r A) ∧
      (T.Nonempty→J.Nonempty→J≠T.powerset→0<∑ A∈J,framedGateScore T r A) := by
  classical
  let R := range (T.card+1)
  let L := R.filter (fun a => 2*a≤T.card)
  let U := R.filter (fun a => ¬ 2*a≤T.card)
  let c (a : ℕ) : ℤ := (T.powersetCard a).card
  let d (a : ℕ) : ℤ := ((T.powersetCard a).filter (·∈J)).card
  let v := framedRankScore T.card r
  let w (a : ℕ) := -v a
  have lo (a : ℕ) (ha : a∈L) : 0≤w a := by
    exact neg_nonneg.mpr (framedRankScore_nonpos _ _ _ (mem_filter.mp ha).2)
  have hi (b : ℕ) (hb : b∈U) : 0≤v b := by
    exact framedRankScore_nonneg _ _ _ (Nat.lt_of_not_ge (mem_filter.mp hb).2)
  have group (K : Finset (Finset V)) (subK : K⊆T.powerset) :
      (∑ A∈K,framedGateScore T r A)=
        (∑ b∈U,v b*(((T.powersetCard b).filter (·∈K)).card:ℤ))-
        ∑ a∈L,w a*(((T.powersetCard a).filter (·∈K)).card:ℤ) := by
    rw [sum_congr rfl (fun A a => framedGateScore_eq_rank T A r (mem_powerset.mp (subK a))),
      sum_by_cube_ranks T K subK]
    rw [←sum_filter_add_sum_filter_not R (fun a => 2*a≤T.card)
      (fun a => (((T.powersetCard a).filter (·∈K)).card:ℤ)*v a)]
    change (∑ a∈L,_) + (∑ b∈U,_) = _
    unfold w
    simp only [neg_mul,sum_neg_distrib]
    ring_nf
    simp only [mul_comm]
    ring
  have full (a : ℕ) : (T.powersetCard a).filter (·∈T.powerset)=T.powersetCard a := by
    apply filter_true_of_mem
    intro A ha
    exact mem_powerset.mpr (mem_powersetCard.mp ha).1
  have eqFull : (∑ a∈L,w a*c a)=∑ b∈U,v b*c b := by
    have h := group T.powerset Subset.rfl
    simp only [framed_powerset_sum_zero,full] at h
    change 0=(∑ b∈U,v b*c b)-(∑ a∈L,w a*c a) at h
    omega
  have pair (a : ℕ) (ha : a∈L) (b : ℕ) (hb : b∈U) : d a*c b≤d b*c a := by
    have al := (mem_filter.mp ha).2
    have bg := Nat.lt_of_not_ge (mem_filter.mp hb).2
    have ab : a≤b := by omega
    have t := powerset_layer_density_le T J a b ab (fun A a B b h =>
      upper A a B (mem_powersetCard.mp b).1 ((mem_powersetCard.mp b).2.symm ▸ bg) h)
    dsimp [d,c]
    exact_mod_cast t
  have dc (a : ℕ) : d a≤c a := by
    dsimp [d,c]
    exact_mod_cast card_filter_le (s:=T.powersetCard a) (p:=(·∈J))
  have p := balanced_rank_transfer U L c d w v (fun a _ => Int.natCast_nonneg _)
    hi lo (fun a _ => Int.natCast_nonneg _) (fun a _ => dc a) pair eqFull
  rw [group J sub]
  change (0≤(∑ b∈U,v b*d b)-(∑ a∈L,w a*d a)) ∧
    (T.Nonempty→J.Nonempty→J≠T.powerset→0<(∑ b∈U,v b*d b)-(∑ a∈L,w a*d a))
  refine ⟨sub_nonneg.mpr p,?_⟩
  intro tn jn ne
  have np := card_pos.mpr tn
  have nU : T.card∈U := by
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  have tJ : T∈J := by
    obtain ⟨A,a⟩ := jn
    exact upper A a T Subset.rfl (by omega) (mem_powerset.mp (sub a))
  have cT : T.powersetCard T.card={T} := by
    ext A
    simp only [mem_powersetCard,mem_singleton]
    exact ⟨fun ⟨s,e⟩ => eq_of_subset_of_card_le s e.ge,fun h => h ▸ ⟨Subset.rfl,rfl⟩⟩
  have cs : c T.card=1 := by simp [c]
  have ds : d T.card=1 := by
    unfold d
    rw [cT,filter_true_of_mem]
    · simp
    · intro A a
      exact (mem_singleton.mp a).symm ▸ tJ
  have deficient : ∃ a∈L,d a<c a := by
    by_cases ej : (∅:Finset V)∈J
    · have miss : ∃ A∈T.powerset,A∉J := by
        by_contra! notMiss
        exact ne (Subset.antisymm sub notMiss)
      obtain ⟨A,a,na⟩ := miss
      have aT := mem_powerset.mp a
      have aR : A.card∈R := mem_range.mpr (Nat.lt_succ_of_le (card_le_card aT))
      have low : 2*A.card≤T.card := by
        by_contra! h
        exact na (upper ∅ ej A aT h (empty_subset _))
      refine ⟨A.card,mem_filter.mpr ⟨aR,low⟩,?_⟩
      have proper : ((T.powersetCard A.card).filter (·∈J)) ⊂ T.powersetCard A.card := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨filter_subset _ _,fun e => na ?_⟩
        have hit := mem_powersetCard.mpr ⟨aT,rfl⟩
        rw [←e] at hit
        exact (mem_filter.mp hit).2
      dsimp [d,c]
      exact_mod_cast card_lt_card proper
    · refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,?_⟩
      simp [c,d,ej]
  obtain ⟨a,ha,da⟩ := deficient
  have wa : 0<w a := neg_pos.mpr (framedRankScore_neg _ _ _ np (mem_filter.mp ha).2)
  have va : 0<v T.card := framedRankScore_pos _ _ _ (by omega)
  have gap : d a*c T.card<d T.card*c a := by simpa only [cs,ds,mul_one,one_mul] using da
  exact sub_pos.mpr (balanced_rank_transfer_strict U L c d w v
    (fun _ _ => Int.natCast_nonneg _) hi lo pair eqFull ⟨a,ha,T.card,nU,wa,va,gap⟩)

theorem central_upper_trace_rank_score
    (T : Finset V) (J : Finset (Finset V)) (r : ℕ) (sub : J⊆T.powerset)
    (upper : ∀ A∈J,∀ B⊆T,T.card<2*B.card→A⊆B→B∈J) :
    0≤∑ A∈J,framedGateScore T r A :=
  (central_upper_trace_balances T J r sub upper).1

/-- An occupied, non-full trace is strictly positive under the same
condition; a full trace contributes exactly zero. -/
theorem central_upper_trace_rank_score_strict
    (T : Finset V) (J : Finset (Finset V)) (r : ℕ) (sub : J⊆T.powerset)
    (upper : ∀ A∈J,∀ B⊆T,T.card<2*B.card→A⊆B→B∈J)
    (tn : T.Nonempty) (jn : J.Nonempty) (ne : J≠T.powerset) :
    0<∑ A∈J,framedGateScore T r A :=
  (central_upper_trace_balances T J r sub upper).2 tn jn ne

private theorem complete_layer_fiber_conditions
    (F : Finset (Finset V)) (T R : Finset V) (k : ℕ) (kp : 0<k) (near : 2*(k-1)≤T.card)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F) (forced : T.powersetCard k⊆F) :
    let J := pointTraceFamily F T R
    J⊆T.powerset ∧ (∀ A∈J,∀ B⊆T,T.card<2*B.card→A⊆B→B∈J) := by
  classical
  intro J
  constructor
  · intro A a
    obtain ⟨B,_,rfl⟩ := mem_image.mp a
    exact mem_powerset.mpr inter_subset_right
  · intro A a B bT bRank aB
    apply stable_all_k_supersets T J k kp _ A a B bT _ aB
    · intro X x C c
      exact trace_add_internal_member F T R X C x (forced c) (mem_powersetCard.mp c).1 cl
    · omega

/-- All k-subsets of a local set force a weighted witness when
2(k-1) is at most its cardinality. This includes all four-subsets
of a six-point set and applies at arbitrary ambient order. -/
theorem cardinalityWeighted_forced_complete_layer
    (F : Finset (Finset V)) (T : Finset V) (nonempty : T.Nonempty)
    (k : ℕ) (kp : 0<k) (near : 2*(k-1)≤T.card)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (forced : T.powersetCard k⊆F) :
    ∃ x∈T,0≤score F x := by
  classical
  have all : 0≤∑ x∈T,score F x := by
    rw [gate_aggregate_split_by_traces F T T Subset.rfl]
    apply sum_nonneg
    intro R _
    obtain ⟨sub,un⟩ := complete_layer_fiber_conditions F T R k kp near cl forced
    exact central_upper_trace_rank_score T _ R.card sub un
  by_contra! none
  exact (not_lt_of_ge all) (sum_neg (fun x xT => none x xT) nonempty)

/-- The aggregate vanishes precisely when every occupied fiber is
a full powerset. Otherwise a strictly positive weighted witness
exists on the local set. -/
theorem cardinalityWeighted_complete_layer_equality
    (F : Finset (Finset V)) (T : Finset V) (nonempty : T.Nonempty)
    (k : ℕ) (kp : 0<k) (near : 2*(k-1)≤T.card)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (forced : T.powersetCard k⊆F) :
    (∑ x∈T,score F x)=0 ↔
      ∀ R∈F.image (fun A => A\T),pointTraceFamily F T R=T.powerset := by
  classical
  rw [gate_aggregate_split_by_traces F T T Subset.rfl]
  constructor
  · intro z R rR
    by_contra no
    obtain ⟨sub,un⟩ := complete_layer_fiber_conditions F T R k kp near cl forced
    obtain ⟨A,a,ar⟩ := mem_image.mp rR
    have rn : (pointTraceFamily F T R).Nonempty :=
      ⟨A∩T,mem_image.mpr ⟨A,mem_filter.mpr ⟨a,ar⟩,rfl⟩⟩
    have pos := central_upper_trace_rank_score_strict T _ R.card sub un nonempty rn no
    have strict : (∑ _∈F.image (fun A => A\T),(0:ℤ)) <
        ∑ S∈F.image (fun A => A\T),∑ P∈pointTraceFamily F T S,framedGateScore T S.card P := by
      apply sum_lt_sum
      · intro S _
        obtain ⟨s,u⟩ := complete_layer_fiber_conditions F T S k kp near cl forced
        exact central_upper_trace_rank_score T _ S.card s u
      · exact ⟨R,rR,pos⟩
    simp only [sum_const_zero,z,lt_self_iff_false] at strict
  · intro full
    apply sum_eq_zero
    intro R r
    rw [full R r,framed_powerset_sum_zero]

#print axioms central_upper_trace_rank_score
#print axioms central_upper_trace_rank_score_strict
#print axioms cardinalityWeighted_forced_complete_layer
#print axioms cardinalityWeighted_complete_layer_equality
end UnionClosedBoundary
