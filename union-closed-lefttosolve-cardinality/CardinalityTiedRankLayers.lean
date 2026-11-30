import CardinalityDilatedRankScores

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem rep_of_block_union (T I : Finset V) (B : V→Finset V)
    (incl : I⊆T) (rep : ∀ x∈T,x∈B x) (dis : (↑T : Set V).PairwiseDisjoint B) :
    (I.biUnion B)∩T=I := by
  classical
  ext x
  constructor
  · intro m
    obtain ⟨b,xT⟩ := mem_inter.mp m
    obtain ⟨y,yI,xy⟩ := mem_biUnion.mp b
    have eq : x=y := by
      by_contra neq
      exact disjoint_left.mp (dis xT (incl yI) neq) (rep x xT) xy
    exact eq.symm ▸ yI
  · intro i
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,i,rep x (incl i)⟩,incl i⟩

private theorem block_trace_eq_biUnion
    (F : Finset (Finset V)) (T : Finset V) (B : V→Finset V) (R : Finset V)
    (rep : ∀ x∈T,x∈B x)
    (tied : ∀ A∈F,∀ x∈T,(x∈A→B x⊆A) ∧ (x∉A→Disjoint A (B x)))
    (P : Finset V) (p : P∈pointTraceFamily F (T.biUnion B) R) :
    (P∩T).biUnion B=P := by
  classical
  obtain ⟨A,a,rfl⟩ := mem_image.mp p
  have af := (mem_filter.mp a).1
  ext y
  constructor
  · intro m
    obtain ⟨x,hit,yx⟩ := mem_biUnion.mp m
    have xT := (mem_inter.mp hit).2
    have xA := (mem_inter.mp (mem_inter.mp hit).1).1
    exact mem_inter.mpr ⟨(tied A af x xT).1 xA yx,mem_biUnion.mpr ⟨x,xT,yx⟩⟩
  · intro m
    obtain ⟨ya,ys⟩ := mem_inter.mp m
    obtain ⟨x,xT,yB⟩ := mem_biUnion.mp ys
    have xA : x∈A := by
      by_contra n
      exact disjoint_left.mp ((tied A af x xT).2 n) ya yB
    have inc : x∈T.biUnion B := mem_biUnion.mpr ⟨x,xT,rep x xT⟩
    exact mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xA,inc⟩,xT⟩,yB⟩

/-- Complete local layers remain forcing when each coordinate is
an indivisible nonempty block of arbitrary size. Count the rank
in blocks; keep the original size in the weighted score. -/
theorem cardinalityWeighted_forced_complete_tied_layer
    (F : Finset (Finset V)) (T : Finset V) (nonempty : T.Nonempty)
    (B : V→Finset V) (rep : ∀ x∈T,x∈B x) (dis : (↑T : Set V).PairwiseDisjoint B)
    (k : ℕ) (kp : 0<k) (near : 2*(k-1)≤T.card)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ x∈T,(x∈A→B x⊆A) ∧ (x∉A→Disjoint A (B x)))
    (forced : ∀ I∈T.powersetCard k,I.biUnion B∈F) :
    ∃ x∈T,0≤score F x := by
  classical
  let U := T.biUnion B
  have tU : T⊆U := fun x h => mem_biUnion.mpr ⟨x,h,rep x h⟩
  let extra (x : V) := (B x).card-1
  have sumPos : 0≤∑ x∈T,score F x := by
    rw [gate_aggregate_split_by_traces F U T tU]
    apply sum_nonneg
    intro R _
    let J := pointTraceFamily F U R
    let K := J.image (·∩T)
    have inv (P : Finset V) (p : P∈J) : (P∩T).biUnion B=P :=
      block_trace_eq_biUnion F T B R rep tied P p
    have inject : Set.InjOn (fun P : Finset V => P∩T) (↑J : Set (Finset V)) := by
      intro A a C c eq
      exact (inv A a).symm.trans ((congrArg (fun P : Finset V => P.biUnion B) eq).trans (inv C c))
    have inK : K⊆T.powerset := by
      intro S h
      obtain ⟨P,_,rfl⟩ := mem_image.mp h
      exact mem_powerset.mpr inter_subset_right
    have stable : ∀ A∈K,∀ I∈T.powersetCard k,A∪I∈K := by
      intro A h I hi
      obtain ⟨P,p,rfl⟩ := mem_image.mp h
      have s : I⊆T := (mem_powersetCard.mp hi).1
      have usub : I.biUnion B⊆U := by
        intro x hx
        obtain ⟨i,iI,xi⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨i,s iI,xi⟩
      have joined := trace_add_internal_member F U R P (I.biUnion B) p (forced I hi) usub cl
      refine mem_image.mpr ⟨P∪I.biUnion B,joined,?_⟩
      rw [union_inter_distrib_right,rep_of_block_union T I B s rep dis]
    have close : ∀ A∈K,∀ S⊆T,T.card<2*S.card→A⊆S→S∈K := by
      intro A a S st hi s
      exact stable_all_k_supersets T K k kp stable A a S st (by omega) s
    have q := central_upper_dilated_rank_score T K R.card extra inK close
    let v (A : Finset V) := framedGateScore T R.card A+gateImbalance T A*(∑ x∈A,(extra x:ℤ))
    change 0≤∑ A∈K,v A at q
    rw [sum_image inject] at q
    have lift (P : Finset V) (p : P∈J) :
        framedGateScore T R.card P=v (P∩T) := by
      let A := P∩T
      have sub : A⊆T := inter_subset_right
      have disA : (↑A : Set V).PairwiseDisjoint B :=
        fun i hi j hj ne => dis (sub hi) (sub hj) ne
      have cardP : P.card=∑ x∈A,(B x).card := by
        rw [←card_biUnion disA]
        exact congrArg card (inv P p).symm
      have parts : (P.card:ℤ)=(A.card:ℤ)+∑ x∈A,(extra x:ℤ) := by
        rw [cardP,Nat.cast_sum]
        have one : (A.card:ℤ)=∑ _∈A,(1:ℤ) := by simp
        rw [one,←sum_add_distrib]
        apply sum_congr rfl
        intro x h
        have positive := card_pos.mpr (show (B x).Nonempty from ⟨x,rep x (sub h)⟩)
        dsimp [extra]
        omega
      have same : P∩T=A := rfl
      have same' : A∩T=A := inter_eq_left.mpr sub
      simp only [v,framedGateScore,memberBlockScore_formula,gateImbalance,same,same',parts]
      ring
    rw [sum_congr rfl lift]
    exact q
  by_contra! no
  exact (not_lt_of_ge sumPos) (sum_neg (fun x xT => no x xT) nonempty)

#print axioms cardinalityWeighted_forced_complete_tied_layer
end UnionClosedBoundary
