import CardinalityWeightedModuleTrace

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem ordinary_law_conditioned {n : ℕ}
    (J M Board : Finset (Finset (Fin n))) (u : Fin n→ℕ) (sub : J⊆Board)
    (ordinary : ∀ K : Finset (Finset (Fin n)),K⊆Board→
      (∀ A∈K,∀ B∈K,A∪B∈K) → (∀ A∈K,∀ B∈M,A∪B∈K) →
      0≤∑ A∈K,maskWeightedOrdinary u A)
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J) (stable : ∀ A∈J,∀ B∈M,A∪B∈J)
    (i : Fin n) :
    0≤∑ A∈J.filter (fun A => i∈A),maskWeightedOrdinary u A := by
  apply ordinary
  · exact (filter_subset _ _).trans sub
  · intro A a B b
    obtain ⟨aJ,ia⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨cl A aJ B (mem_filter.mp b).1,mem_union_left _ ia⟩
  · intro A a B b
    obtain ⟨aJ,ia⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨stable A aJ B b,mem_union_left _ ia⟩

/-- A uniform ordinary law on all closed and stable local families
also holds in every positive membership fiber. Thus arbitrary
nonnegative size increments on the occupied coordinates are safe. -/
theorem mask_local_law_with_size_increments {n : ℕ}
    (J M Board : Finset (Finset (Fin n))) (u extra : Fin n→ℕ) (r : ℕ) (sub : J⊆Board)
    (localLaw : ∀ K : Finset (Finset (Fin n)),K⊆Board→
      (∀ A∈K,∀ B∈K,A∪B∈K) → (∀ A∈K,∀ B∈M,A∪B∈K) →
      (0≤∑ A∈K,maskWeightedIntrinsic u A) ∧ (0≤∑ A∈K,maskWeightedOrdinary u A))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J) (stable : ∀ A∈J,∀ B∈M,A∪B∈J) :
    0≤∑ A∈J,(maskWeightedIntrinsic u A+
      ((r:ℤ)+(∑ i∈A,(extra i:ℤ)))*maskWeightedOrdinary u A) := by
  obtain ⟨base,outside⟩ := localLaw J sub cl stable
  simp only [add_mul,sum_add_distrib,←mul_sum]
  apply add_nonneg base (add_nonneg (mul_nonneg (Int.natCast_nonneg _) outside) ?_)
  have eq :
      (∑ A∈J, (∑ i∈A,(extra i:ℤ))*maskWeightedOrdinary u A) =
        ∑ i : Fin n,(extra i:ℤ)*∑ A∈J.filter (fun A => i∈A),maskWeightedOrdinary u A := by
    calc
      _ = ∑ A∈J,∑ i : Fin n,if i∈A then (extra i:ℤ)*maskWeightedOrdinary u A else 0 := by
        apply sum_congr rfl
        intro A _
        rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_mul]
      _ = ∑ i : Fin n,∑ A∈J,if i∈A then (extra i:ℤ)*maskWeightedOrdinary u A else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [←sum_filter,mul_sum]
  rw [eq]
  exact sum_nonneg (fun i _ => mul_nonneg (Int.natCast_nonneg _)
    (ordinary_law_conditioned J M Board u sub (fun K h a b => (localLaw K h a b).2) cl stable i))

/-- A verified local law for ordinary and weighted scores on the
same coefficients transfers to tied coordinate blocks of
arbitrary, possibly unequal sizes. -/
theorem weighted_witness_from_forced_tied_blocks_of_board {n : ℕ}
    (F : Finset (Finset V)) (B : Fin n→Finset V) (rep : Fin n→V)
    (repIn : ∀ i,rep i∈B i)
    (dis : (Set.univ : Set (Fin n)).PairwiseDisjoint B)
    (M Board : Finset (Finset (Fin n))) (u : Fin n→ℕ) (i₀ : Fin n) (pos : 0<u i₀)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ i,(rep i∈A→B i⊆A) ∧ (rep i∉A→Disjoint A (B i)))
    (forced : ∀ I∈M,I.biUnion B∈F)
    (admissible : ∀ A∈F,((univ:Finset (Fin n)).filter (fun i => rep i∈A))∈Board)
    (localLaw : ∀ J : Finset (Finset (Fin n)),J⊆Board→
      (∀ A∈J,∀ C∈J,A∪C∈J) → (∀ A∈J,∀ C∈M,A∪C∈J) →
      (0≤∑ A∈J,maskWeightedIntrinsic u A) ∧ (0≤∑ A∈J,maskWeightedOrdinary u A)) :
    ∃ i : Fin n,0≤score F (rep i) := by
  classical
  let U := (univ:Finset (Fin n)).biUnion B
  let q (A : Finset V) := (univ:Finset (Fin n)).filter (fun i => rep i∈A)
  let extra (i : Fin n) := (B i).card-1
  have repU (i : Fin n) : rep i∈U := mem_biUnion.mpr ⟨i,mem_univ _,repIn i⟩
  have qi (A : Finset V) (i : Fin n) : i∈q A↔rep i∈A := by simp [q]
  have qu (A C : Finset V) : q (A∪C)=q A∪q C := by ext i; simp only [qi,mem_union]
  have qB (S : Finset (Fin n)) : q (S.biUnion B)=S := by
    ext i
    rw [qi]
    constructor
    · intro h
      obtain ⟨j,jS,ij⟩ := mem_biUnion.mp h
      have eq : i=j := by
        by_contra n
        exact disjoint_left.mp (dis (Set.mem_univ i) (Set.mem_univ j) n) (repIn i) ij
      exact eq.symm ▸ jS
    · intro h
      exact mem_biUnion.mpr ⟨i,h,repIn i⟩
  have fibers (R : Finset V) :
      0≤∑ i : Fin n,(u i:ℤ)*
        (score (pointTraceFamily F U R) (rep i)+(R.card:ℤ)*ordinaryBalance (pointTraceFamily F U R) (rep i)) := by
    let H := pointTraceFamily F U R
    let J := H.image q
    have recover (P : Finset V) (p : P∈H) : (q P).biUnion B=P := by
      obtain ⟨A,a,rfl⟩ := mem_image.mp p
      have af := (mem_filter.mp a).1
      ext z
      constructor
      · intro h
        obtain ⟨i,it,zi⟩ := mem_biUnion.mp h
        have ir := (mem_inter.mp ((qi _ _).mp it)).1
        exact mem_inter.mpr ⟨(tied A af i).1 ir zi,mem_biUnion.mpr ⟨i,mem_univ _,zi⟩⟩
      · intro h
        obtain ⟨za,zu⟩ := mem_inter.mp h
        obtain ⟨i,_,zi⟩ := mem_biUnion.mp zu
        have hit : rep i∈A := by
          by_contra avoid
          exact disjoint_left.mp ((tied A af i).2 avoid) za zi
        exact mem_biUnion.mpr ⟨i,(qi _ _).mpr (mem_inter.mpr ⟨hit,repU i⟩),zi⟩
    have inj : Set.InjOn q (↑H : Set (Finset V)) := by
      intro A a C c same
      exact (recover A a).symm.trans ((congrArg (fun P : Finset (Fin n) => P.biUnion B) same).trans (recover C c))
    have clJ : ∀ A∈J,∀ C∈J,A∪C∈J := by
      intro A a C c
      obtain ⟨P,p,rfl⟩ := mem_image.mp a
      obtain ⟨Q,h,rfl⟩ := mem_image.mp c
      exact mem_image.mpr ⟨P∪Q,pointTraceFamily_closed F U R cl _ p _ h,qu P Q⟩
    have stableJ : ∀ A∈J,∀ C∈M,A∪C∈J := by
      intro A a C c
      obtain ⟨P,p,rfl⟩ := mem_image.mp a
      have within : C.biUnion B⊆U := by
        intro z zz
        obtain ⟨i,_,zi⟩ := mem_biUnion.mp zz
        exact mem_biUnion.mpr ⟨i,mem_univ _,zi⟩
      exact mem_image.mpr ⟨P∪C.biUnion B,trace_add_internal_member F U R P _ p (forced C c) within cl,
        by rw [qu,qB]⟩
    have jBoard : J⊆Board := by
      intro A a
      obtain ⟨P,p,rfl⟩ := mem_image.mp a
      obtain ⟨C,c,rfl⟩ := mem_image.mp p
      have eq : q (C∩U)=q C := by
        ext i
        simp only [qi,mem_inter,repU,and_true]
      rw [eq]
      exact admissible C (mem_filter.mp c).1
    have budget := mask_local_law_with_size_increments J M Board u extra R.card jBoard localLaw clJ stableJ
    rw [sum_image inj] at budget
    have lift (P : Finset V) (p : P∈H) :
        (∑ i : Fin n,(u i:ℤ)*(contribution (rep i) P+(R.card:ℤ)*(if rep i∈P then 1 else -1))) =
          maskWeightedIntrinsic u (q P)+
            ((R.card:ℤ)+(∑ i∈q P,(extra i:ℤ)))*maskWeightedOrdinary u (q P) := by
      let A := q P
      have disA : (↑A : Set (Fin n)).PairwiseDisjoint B :=
        fun i _ j _ ne => dis (Set.mem_univ i) (Set.mem_univ j) ne
      have cP : P.card=∑ i∈A,(B i).card := by
        rw [←card_biUnion disA]
        exact congrArg card (recover P p).symm
      have parts : (P.card:ℤ)=(A.card:ℤ)+∑ i∈A,(extra i:ℤ) := by
        rw [cP,Nat.cast_sum]
        have one : (A.card:ℤ)=∑ _∈A,(1:ℤ) := by simp
        rw [one,←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        have positive := card_pos.mpr (show (B i).Nonempty from ⟨rep i,repIn i⟩)
        dsimp [extra]
        omega
      unfold maskWeightedIntrinsic maskWeightedOrdinary
      rw [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have same : i∈q P↔rep i∈P := qi P i
      change (u i:ℤ)*(contribution (rep i) P+(R.card:ℤ)*(if rep i∈P then 1 else -1)) =
        (u i:ℤ)*contribution i A +
          ((R.card:ℤ)+(∑ i∈A,(extra i:ℤ)))*((u i:ℤ)*(if i∈A then 1 else -1))
      unfold contribution
      by_cases present : rep i∈P
      · simp only [present,if_true,parts,show i∈A from same.mpr present]
        ring
      · have no : i∉A := fun h => present (same.mp h)
        simp only [present,no,if_false,parts]
        ring
    change 0≤∑ i : Fin n,(u i:ℤ)*(score H (rep i)+(R.card:ℤ)*ordinaryBalance H (rep i))
    unfold score ordinaryBalance
    simp only [mul_sum,←sum_add_distrib]
    rw [sum_comm,sum_congr rfl lift]
    exact budget
  have total : 0≤∑ i : Fin n,(u i:ℤ)*score F (rep i) := by
    have sc (i : Fin n) (_ : i∈(univ:Finset (Fin n))) := score_eq_trace_fiber_sum F U (rep i) (repU i)
    rw [sum_congr rfl (fun i m => congrArg (fun v : ℤ => (u i:ℤ)*v) (sc i m))]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_nonneg (fun R _ => fibers R)
  by_contra! no
  exact (not_lt_of_ge total) (mask_positive_presence u i₀ pos (fun i => score F (rep i)) no)

theorem weighted_witness_from_forced_tied_blocks {n : ℕ}
    (F : Finset (Finset V)) (B : Fin n→Finset V) (rep : Fin n→V)
    (repIn : ∀ i,rep i∈B i)
    (dis : (Set.univ : Set (Fin n)).PairwiseDisjoint B)
    (M : Finset (Finset (Fin n))) (u : Fin n→ℕ) (i₀ : Fin n) (pos : 0<u i₀)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ i,(rep i∈A→B i⊆A) ∧ (rep i∉A→Disjoint A (B i)))
    (forced : ∀ I∈M,I.biUnion B∈F)
    (localLaw : ∀ J : Finset (Finset (Fin n)),
      (∀ A∈J,∀ C∈J,A∪C∈J) → (∀ A∈J,∀ C∈M,A∪C∈J) →
      (0≤∑ A∈J,maskWeightedIntrinsic u A) ∧ (0≤∑ A∈J,maskWeightedOrdinary u A)) :
    ∃ i : Fin n,0≤score F (rep i) := by
  classical
  exact weighted_witness_from_forced_tied_blocks_of_board F B rep repIn dis M univ u i₀ pos cl tied
    forced (fun _ _ => mem_univ _) (fun J _ => localLaw J)

#print axioms mask_local_law_with_size_increments
#print axioms weighted_witness_from_forced_tied_blocks
end UnionClosedBoundary
