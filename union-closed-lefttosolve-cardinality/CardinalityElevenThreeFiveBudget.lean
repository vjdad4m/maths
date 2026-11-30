import CardinalityElevenThreeFiveCertified
import CardinalitySmall

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

/-- Verified cost of the low members inside any of three fixed quintics.
Only a portion of rank-seven and rank-eight credit is charged here, leaving
the rest available for the outer quartic packing. -/
theorem three_five_inner_budget
    (atlas : ∀ p : TriFiveProfile, p.valid → Nonempty (TriFiveCertified p))
    (F : Finset (Finset V)) (U A B C : Finset V) (u : U.card=11)
    (hsub : ∀ X∈F,X⊆U) (hu : ∀ X∈F, ∀ Y∈F, X∪Y∈F)
    (aF : A∈F) (bF : B∈F) (cF : C∈F)
    (a5 : A.card=5) (b5 : B.card=5) (c5 : C.card=5) (bc : B≠C)
    (ab_ac : (A∩B).card≤(A∩C).card) (ac_bc : (A∩C).card≤(B∩C).card)
    (cls : ∀ X∈F, X.card=5 → X=A∨X=B∨X=C) :
    23*(F.filter (fun X => X.card=3 ∧ (X⊆A∨X⊆B∨X⊆C))).card +
      19*(F.filter (fun X => X.card=4 ∧ (X⊆A∨X⊆B∨X⊆C))).card ≤
      445+(F.filter (fun X => X.card=6)).card+9*(F.filter (fun X => X.card=7)).card+
      23*(F.filter (fun X => X.card=8)).card+61*(F.filter (fun X => X.card=9)).card := by
  classical
  obtain ⟨p,f,pOK,lim,rank,join,meet,inj,masks⟩ :=
    triFive_normalize U A B C u (hsub _ aF) (hsub _ bF) (hsub _ cF)
      a5 b5 c5 bc ab_ac ac_bc
  obtain ⟨cert⟩ := atlas p pOK
  let I := cert.xs.toFinset
  let v (x : ℕ) : ℤ := if x∈F.image f then 1 else 0
  have yes (x : ℕ) (h : x∈F.image f) : v x=1 := if_pos h
  have noV (x : ℕ) (h : x∉F.image f) : v x=0 := if_neg h
  have binary (a : ℕ) : v a=0∨v a=1 := by
    by_cases h : a∈F.image f
    · exact Or.inr (yes a h)
    · exact Or.inl (noV a h)
  have known (x : ℕ) (xs : x∈p.masks) : v x=1 := by
    rw [masks] at xs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at xs
    rcases xs with rfl|rfl|rfl
    · exact yes _ (mem_image_of_mem _ aF)
    · exact yes _ (mem_image_of_mem _ bF)
    · exact yes _ (mem_image_of_mem _ cF)
  have forbid (x : ℕ) (x5 : (decode 11 x).card=5) (no : x∉p.masks) : v x=0 := by
    dsimp [v]
    apply if_neg
    intro m
    obtain ⟨X,xF,e⟩ := mem_image.mp m
    have r := rank _ (hsub _ xF)
    rw [e,x5] at r
    apply no
    rw [masks,←e]
    rcases cls _ xF r.symm with rfl|rfl|rfl <;> simp
  have closed (a b : ℕ) : v a+v b-v (a|||b)≤1 := by
    by_cases h : a∈F.image f
    · by_cases q : b∈F.image f
      · obtain ⟨X,xF,rfl⟩ := mem_image.mp h
        obtain ⟨Y,yF,rfl⟩ := mem_image.mp q
        have w : (f X|||f Y)∈F.image f :=
          join X Y ▸ mem_image_of_mem f (hu X xF Y yF)
        rw [yes _ (mem_image_of_mem f xF),yes _ (mem_image_of_mem f yF),yes _ w]
        decide
      · rw [yes _ h,noV _ q]
        rcases binary (a|||b) with d|d <;> omega
    · rw [noV _ h]
      rcases binary b with q|q <;> rcases binary (a|||b) with r|r <;> omega
  have estimate := triCreditCheck_sound p.masks cert.xs cert.rows cert.scale cert.verified v binary known forbid closed
  let inside (X : Finset V) := X⊆A∨X⊆B∨X⊆C
  have and_bit (X Y : Finset V) (xF : X∈F) (yF : Y∈F) :
      f X&&&f Y=f X ↔ X⊆Y := by
    rw [←meet]
    refine ⟨fun e => (inter_eq_left.mp (inj _ (inter_subset_left.trans (hsub _ xF))
      _ (hsub _ xF) e)),fun h => congrArg f (inter_eq_left.mpr h)⟩
  have coded (X : Finset V) (xF : X∈F) :
      triInside p.masks (f X) ↔ (X.card=3∨X.card=4)∧inside X := by
    rw [triInside,rank _ (hsub _ xF),masks]
    simp [inside,and_bit X A xF aF,and_bit X B xF bF,and_bit X C xF cF]
  let q (X : Finset V) : ℤ :=
    (if X.card=3 ∧ inside X then 23 else 0)+(if X.card=4 ∧ inside X then 19 else 0)-
    (if X.card=6 then 1 else 0)-(if X.card=7 then 9 else 0)-
    (if X.card=8 then 23 else 0)-(if X.card=9 then 61 else 0)
  have eqQ (X : Finset V) (xF : X∈F) : triCredit p.masks (f X)=q X := by
    unfold triCredit q
    simp only [coded X xF,rank _ (hsub _ xF)]
    by_cases i : inside X <;> by_cases k : X.card=3 <;> by_cases l : X.card=4
    all_goals simp [i,k,l]
    all_goals split_ifs <;> omega
  let H := F.filter (fun X => f X∈I)
  have img : H.image f = I.filter (·∈ F.image f) := by
    ext x
    constructor
    · intro m
      obtain ⟨X,xH,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨(mem_filter.mp xH).2,mem_image_of_mem f (mem_filter.mp xH).1⟩
    · intro m
      obtain ⟨xI,hit⟩ := mem_filter.mp m
      obtain ⟨X,xF,rfl⟩ := mem_image.mp hit
      exact mem_image_of_mem f (mem_filter.mpr ⟨xF,xI⟩)
  have iH : Set.InjOn f (↑H : Set (Finset V)) := by
    intro X xH Y yH e
    exact inj _ (hsub _ (mem_filter.mp (show X∈H from xH)).1)
      _ (hsub _ (mem_filter.mp (show Y∈H from yH)).1) e
  have substitute : (∑ x∈I, triCredit p.masks x*v x)=∑ X∈H,q X := by
    simp_rw [v,mul_ite,mul_one,mul_zero]
    rw [←sum_filter,←img,sum_image iH]
    exact sum_congr rfl fun X xH => eqQ X (mem_filter.mp xH).1
  have bound : (∑ X∈F,q X)≤445 := by
    apply le_trans ?_ (substitute ▸ estimate)
    unfold H
    rw [sum_filter]
    apply sum_le_sum
    intro X xF
    by_cases yes : f X∈I
    · rw [if_pos yes]
    · rw [if_neg yes]
      have no : ¬((X.card=3∨X.card=4)∧inside X) := by
        intro h
        exact yes (List.mem_toFinset.mpr (cert.verified.2.2.1 _ (List.mem_range.mpr (lim X))
          ((coded X xF).mpr h)))
      have h3 : ¬(X.card=3 ∧ inside X) := fun h => no ⟨Or.inl h.1,h.2⟩
      have h4 : ¬(X.card=4 ∧ inside X) := fun h => no ⟨Or.inr h.1,h.2⟩
      unfold q
      simp only [if_neg h3,if_neg h4,zero_add]
      split_ifs <;> decide
  have part (r : ℕ) (c : ℤ) :
      (∑ X∈F, if X.card=r ∧ inside X then c else 0) =
        ((F.filter (fun X => X.card=r ∧ inside X)).card:ℤ)*c := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul]
  simp only [q, sum_sub_distrib,sum_add_distrib,part,←sum_filter,sum_const,nsmul_eq_mul] at bound
  have wanted :
      23*((F.filter (fun X => X.card=3 ∧ inside X)).card:ℤ) +
        19*((F.filter (fun X => X.card=4 ∧ inside X)).card:ℤ) ≤
      445+((F.filter (fun X => X.card=6)).card:ℤ)+9*((F.filter (fun X => X.card=7)).card:ℤ)+
        23*((F.filter (fun X => X.card=8)).card:ℤ)+61*((F.filter (fun X => X.card=9)).card:ℤ) := by
    change ((F.filter (fun X => X.card=3 ∧ inside X)).card:ℤ)*23+
      ((F.filter (fun X => X.card=4 ∧ inside X)).card:ℤ)*19 -
      ((F.filter (fun X => X.card=6)).card:ℤ)*1-((F.filter (fun X => X.card=7)).card:ℤ)*9-
      ((F.filter (fun X => X.card=8)).card:ℤ)*23-((F.filter (fun X => X.card=9)).card:ℤ)*61≤445 at bound
    omega
  exact_mod_cast wanted

#print axioms three_five_inner_budget
end UnionClosedBoundary.FiniteMask
