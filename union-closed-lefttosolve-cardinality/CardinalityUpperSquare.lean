import CardinalityCutLift

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A core cut lifts through the whole upper square on two optional points.
The top and the two coatoms must be present; the bottom is optional.
Their total contribution is nonnegative at every coordinate. -/
theorem cardinalityWeighted_cut_upper_square
    (F : Finset (Finset V)) (U C : Finset V) (a b : V)
    (htop : U∈F) (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (cU : C⊆U) (cn : C.Nonempty) (aU : a∈U) (bU : b∈U)
    (ab : a≠b) (ac : a∉C) (bc : b∉C)
    (aF : U.erase a∈F) (bF : U.erase b∈F)
    (contains : ∀ A∈F, ¬Disjoint C A → (U.erase a).erase b⊆A)
    (small : ∀ G : Finset (Finset V), (∃ A∈G, A.Nonempty) →
      (∀ A∈G, ∀ B∈G, A∪B∈G) → (G.biUnion id).card≤(U\C).card →
      ∃ y : V, (∑ A∈G.filter (fun A => y∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => y∈A), A.card) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  let P := U.erase a
  let Q := U.erase b
  let R := P.erase b
  have cR : C⊆R := by
    intro x xC
    exact mem_erase.mpr ⟨fun h => bc (h ▸ xC),
      mem_erase.mpr ⟨fun h => ac (h ▸ xC),cU xC⟩⟩
  have dd (A : Finset V) (aF : A∈F) (aH : ¬Disjoint C A) :
      A=U ∨ A=P ∨ A=Q ∨ A=R := by
    have top := hsub _ aF
    have sub := contains _ aF aH
    by_cases ma : a∈A <;> by_cases mb : b∈A
    · left
      apply Subset.antisymm top
      intro y yU
      by_cases ya : y=a
      · exact ya ▸ ma
      by_cases yb : y=b
      · exact yb ▸ mb
      exact sub (mem_erase.mpr ⟨yb,mem_erase.mpr ⟨ya,yU⟩⟩)
    · right; right; left
      apply Subset.antisymm
      · intro y yA
        exact mem_erase.mpr ⟨fun e => mb (e ▸ yA),top yA⟩
      · intro y hy
        obtain ⟨yb,yU⟩ := mem_erase.mp hy
        by_cases ya : y=a
        · exact ya ▸ ma
        exact sub (mem_erase.mpr ⟨yb,mem_erase.mpr ⟨ya,yU⟩⟩)
    · right; left
      apply Subset.antisymm
      · intro y yA
        exact mem_erase.mpr ⟨fun e => ma (e ▸ yA),top yA⟩
      · intro y hy
        obtain ⟨ya,yU⟩ := mem_erase.mp hy
        by_cases yb : y=b
        · exact yb ▸ mb
        exact sub (mem_erase.mpr ⟨yb,mem_erase.mpr ⟨ya,yU⟩⟩)
    · right; right; right
      apply Subset.antisymm _ sub
      intro y yA
      exact mem_erase.mpr ⟨fun e => mb (e ▸ yA),mem_erase.mpr ⟨fun e => ma (e ▸ yA),top yA⟩⟩
  refine cardinalityWeighted_cut_lift F U C htop hsub hu cU cn small
    (fun A aF aH => cR.trans (contains A aF aH)) ?_
  intro y yUC
  have yU := (mem_sdiff.mp yUC).1
  refine ⟨y,yU,fun _ _ t => t,?_⟩
  let H := F.filter (fun A => ¬Disjoint C A)
  have pU : P⊆U := erase_subset _ _
  have qU : Q⊆U := erase_subset _ _
  have cP : C⊆P := cR.trans (erase_subset _ _)
  have cQ : C⊆Q := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => bc (e ▸ hx),cU hx⟩
  have hit (A : Finset V) (cA : C⊆A) : ¬Disjoint C A := by
    obtain ⟨x,xc⟩ := cn
    exact fun d => disjoint_left.mp d xc (cA xc)
  have uH : U∈H := mem_filter.mpr ⟨htop,hit _ cU⟩
  have pH : P∈H := mem_filter.mpr ⟨aF,hit _ cP⟩
  have qH : Q∈H := mem_filter.mpr ⟨bF,hit _ cQ⟩
  have aQ : a∈Q := mem_erase.mpr ⟨ab,aU⟩
  have bP : b∈P := mem_erase.mpr ⟨ab.symm,bU⟩
  have pu : P≠U := fun e => (notMem_erase a U) (show a∈P from e.symm ▸ aU)
  have qu : Q≠U := fun e => (notMem_erase b U) (show b∈Q from e.symm ▸ bU)
  have qp : Q≠P := fun e => (notMem_erase a U) (show a∈P from e ▸ aQ)
  have pH' : P∈H.erase U := mem_erase.mpr ⟨pu,pH⟩
  have qH' : Q∈(H.erase U).erase P := mem_erase.mpr ⟨qp,mem_erase.mpr ⟨qu,qH⟩⟩
  have np : P.card=U.card-1 := card_erase_of_mem aU
  have nq : Q.card=U.card-1 := card_erase_of_mem bU
  have nr : R.card=U.card-2 := by
    dsimp [R]
    rw [card_erase_of_mem bP,np]
    omega
  have pos := card_pos.mpr (show P.Nonempty from ⟨b,bP⟩)
  let J := ((H.erase U).erase P).erase Q
  have only (A : Finset V) (aj : A∈J) : A=R := by
    obtain ⟨nq,h⟩ := mem_erase.mp aj
    obtain ⟨np,g⟩ := mem_erase.mp h
    obtain ⟨nu,p⟩ := mem_erase.mp g
    obtain ⟨ha,hit⟩ := mem_filter.mp p
    rcases dd A ha hit with v|v|v|v
    · exact (nu v).elim
    · exact (np v).elim
    · exact (nq v).elim
    · exact v
  have low : 1-(U.card:ℤ) ≤ ∑ A∈J, contribution y A := by
    by_cases yes : R∈J
    · have eq : J={R} := by
        ext A
        simp only [mem_singleton]
        exact ⟨only A,fun e => e.symm ▸ yes⟩
      rw [eq,sum_singleton]
      by_cases yr : y∈R <;> simp [contribution,yr] <;> omega
    · have eq : J=∅ := eq_empty_iff_forall_notMem.mpr (fun A h => yes (only A h ▸ h))
      rw [eq,sum_empty]
      omega
  have pu' : y∈P ↔ y≠a := by simp [P,yU]
  have qu' : y∈Q ↔ y≠b := by simp [Q,yU]
  have enough : (U.card:ℤ)-1 ≤ contribution y Q+contribution y P+contribution y U := by
    simp only [contribution,pu',qu',if_pos yU]
    by_cases ya : y=a <;> by_cases yb : y=b
    · exact (ab (ya.symm.trans yb)).elim
    all_goals simp [ya,yb,ab,ab.symm]; omega
  change 0≤score H y
  unfold score
  rw [←sum_erase_add _ _ uH,←sum_erase_add _ _ pH',←sum_erase_add _ _ qH']
  change 0 ≤ (∑ A∈J, contribution y A) + contribution y Q + contribution y P + contribution y U
  omega

#print axioms cardinalityWeighted_cut_upper_square
end UnionClosedBoundary
