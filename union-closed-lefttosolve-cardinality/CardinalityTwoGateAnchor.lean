import CardinalityPointTraceDecomposition

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Two designated points in an anchor suffice when every proper trace
on that anchor is confined to those two points. The exterior,
intersections among other members, and anchor size are unrestricted. -/
theorem cardinalityWeighted_two_gate_anchor
    (F : Finset (Finset V)) (T : Finset V) (x y : V) (xy : x≠y)
    (xt : x∈T) (yt : y∈T) (tF : T∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (gate : ∀ A∈F,(A∩T)⊆({x,y}:Finset V) ∨ T⊆A) :
    ∃ z∈({x,y}:Finset V),0≤score F z := by
  classical
  let K : Finset V := {x,y}
  have k2 : K.card=2 := by simp [K,xy]
  have kT : K⊆T := by change ({x,y}:Finset V)⊆T; rw [insert_subset_iff,singleton_subset_iff]; exact ⟨xt,yt⟩
  have minT : 2≤T.card := k2 ▸ card_le_card kT
  have fiberNonneg (R : Finset V) (r : R∈F.image (fun A => A\T)) :
      0≤ ∑ A∈outsideFiber F T R,memberBlockScore K A := by
    obtain ⟨S,sF,sR⟩ := mem_image.mp r
    have disRT : Disjoint R T := by
      apply Finset.disjoint_left.mpr
      intro u ur ut
      exact (mem_sdiff.mp (sR.symm ▸ ur)).2 ut
    have disRK := disRT.mono_right kT
    have nx : x∉R := fun m => Finset.disjoint_left.mp disRT m xt
    have ny : y∉R := fun m => Finset.disjoint_left.mp disRT m yt
    let B := R∪T
    let H := outsideFiber F T R
    have bF : B∈F := by
      change R∪T∈F
      rw [←sR,sdiff_union_self_eq_union]
      exact cl S sF T tF
    have rB : B\T=R := by
      ext u
      simp only [B,mem_sdiff,mem_union]
      exact ⟨fun ⟨m,not⟩ => m.resolve_right not,
        fun m => ⟨Or.inl m,fun t => Finset.disjoint_left.mp disRT m t⟩⟩
    have bH : B∈H := mem_filter.mpr ⟨bF,rB⟩
    have bK : B∩K=K := inter_eq_right.mpr (kT.trans subset_union_right)
    have bscore : memberBlockScore K B=2*((R.card:ℤ)+(T.card:ℤ)) := by
      rw [memberBlockScore_formula,bK,k2,show B.card=R.card+T.card from card_union_of_disjoint disRT,Nat.cast_add]
      ring
    let E := H.erase B
    let low (A : Finset V) : ℤ :=
      (if A=R then -(2*(R.card:ℤ)+2) else 0)+
      (if A=insert x R then -1 else 0)+
      (if A=insert y R then -1 else 0)
    have xInsNoY : y∉insert x R := by simp [ny,xy.symm]
    have yInsNoX : x∉insert y R := by simp [nx,xy]
    have xInsNe : insert x R≠R := fun q => nx (q ▸ (mem_insert_self x R))
    have yInsNe : insert y R≠R := fun q => ny (q ▸ (mem_insert_self y R))
    have diffIns : insert x R≠insert y R :=
      fun q => yInsNoX (q ▸ (mem_insert_self x R))
    have lower (A : Finset V) (aE : A∈E) : low A≤memberBlockScore K A := by
      obtain ⟨_,aH⟩ := mem_erase.mp aE
      obtain ⟨aF,ar⟩ := mem_filter.mp aH
      have same (Q : Finset V) (q : A∩T=Q) : A=R∪Q := by
        calc
          A = (A\T)∪(A∩T) := (sdiff_union_inter A T).symm
          _ = R∪Q := by rw [ar,q]
      have separate (notBoth : ¬T⊆A) : A∩T⊆K := (gate A aF).resolve_right notBoth
      by_cases xa : x∈A
      · by_cases ya : y∈A
        · have ar' : A≠R := fun e => nx (e ▸ xa)
          have ax' : A≠insert x R := fun e => xInsNoY (e ▸ ya)
          have ay' : A≠insert y R := fun e => yInsNoX (e ▸ xa)
          have h : A∩K=K := inter_eq_right.mpr (by change ({x,y}:Finset V)⊆A; rw [insert_subset_iff,singleton_subset_iff]; exact ⟨xa,ya⟩)
          have w := memberBlockScore_nonnegative_of_majority K A (by rw [h,k2]; decide)
          simpa [low,ar',ax',ay'] using w
        have sub := separate (fun tt => ya (tt yt))
        have cut : A∩T={x} := by
          ext u
          constructor
          · intro h
            have uK := sub h
            simp only [K,mem_insert,mem_singleton] at uK ⊢
            exact uK.resolve_right (fun e => ya (e ▸ (mem_inter.mp h).1))
          · intro h
            obtain rfl := mem_singleton.mp h
            exact mem_inter.mpr ⟨xa,xt⟩
        have eq : A=insert x R := (same {x} cut).trans (by ext u; simp)
        have cutK : A∩K={x} := by
          ext u
          simp only [K,mem_inter,mem_insert,mem_singleton]
          constructor
          · rintro ⟨a,rfl|rfl⟩
            · rfl
            · exact False.elim (ya a)
          · rintro rfl
            exact ⟨xa,Or.inl rfl⟩
        have w : memberBlockScore K A=-1 := by
          rw [memberBlockScore_formula,cutK,card_singleton,k2]
          ring
        rw [w,eq]
        simp [low,xInsNe,diffIns]
      by_cases ya : y∈A
      · have sub := separate (fun tt => xa (tt xt))
        have cut : A∩T={y} := by
          ext u
          constructor
          · intro h
            have uK := sub h
            simp only [K,mem_insert,mem_singleton] at uK ⊢
            exact uK.resolve_left (fun e => xa (e ▸ (mem_inter.mp h).1))
          · intro h
            obtain rfl := mem_singleton.mp h
            exact mem_inter.mpr ⟨ya,yt⟩
        have eq : A=insert y R := (same {y} cut).trans (by ext u; simp)
        have cutK : A∩K={y} := by
          ext u
          simp only [K,mem_inter,mem_insert,mem_singleton]
          constructor
          · rintro ⟨a,rfl|rfl⟩
            · exact False.elim (xa a)
            · rfl
          · rintro rfl
            exact ⟨ya,Or.inr rfl⟩
        have w : memberBlockScore K A=-1 := by
          rw [memberBlockScore_formula,cutK,card_singleton,k2]
          ring
        rw [w,eq]
        simp [low,yInsNe,diffIns.symm]
      have sub := separate (fun tt => xa (tt xt))
      have cut : A∩T=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u m
        have hh := sub m
        simp only [K,mem_insert,mem_singleton] at hh
        rcases hh with rfl|rfl
        · exact xa (mem_inter.mp m).1
        · exact ya (mem_inter.mp m).1
      have eq : A=R := (same ∅ cut).trans (union_empty _)
      have w : memberBlockScore K A= -(2*(R.card:ℤ)+2) := by
        rw [eq,memberBlockScore_formula,Finset.disjoint_iff_inter_eq_empty.mp disRK,k2,card_empty]
        ring
      rw [w,eq]
      simp [low,xInsNe.symm,yInsNe.symm]
    have sumLow : -(2*(R.card:ℤ)+4)≤∑ A∈E,low A := by
      unfold low
      rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',sum_ite_eq']
      by_cases e : R∈E <;> by_cases a : insert x R∈E <;> by_cases b : insert y R∈E <;>
        simp [e,a,b] <;> omega
    have rest := sumLow.trans (sum_le_sum lower)
    change 0≤∑ A∈H,memberBlockScore K A
    rw [←sum_erase_add H _ bH,bscore]
    change 0≤(∑ A∈E,memberBlockScore K A)+2*((R.card:ℤ)+(T.card:ℤ))
    omega
  have total : 0≤∑ z∈K,score F z := by
    unfold score
    rw [sum_comm]
    change 0≤∑ A∈F,memberBlockScore K A
    rw [←sum_fiberwise_of_maps_to ((fun A (a : A∈F) =>
      mem_image_of_mem (fun B => B\T) a)) (memberBlockScore K)]
    exact sum_nonneg (fun R r => fiberNonneg R r)
  by_contra! no
  have n : K.Nonempty := ⟨x,by simp [K]⟩
  exact (not_lt_of_ge total) (sum_neg (fun z h => no z h) n)

#print axioms cardinalityWeighted_two_gate_anchor
end UnionClosedBoundary
