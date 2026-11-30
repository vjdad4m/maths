import CardinalityElevenSixLargeBlock

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

private theorem sixQuotientMask_check : ∀ m : Fin 2048, allowsShape 11 sixLargeShape m.val=true →
    m.val.testBit 5=true → m.val=2016+m.val%32 := by decide +kernel

private theorem sixQuotientKnown : ∀ t∈sixUpperKnown,
    2016+t∈shapeKnown 11 sixLargeShape ∧ (2016+t).testBit 5=true ∧
      (2016+t)%32=t := by decide +kernel

private theorem sixQuotientJoin : ∀ a b : Fin 32,
    ((2016+a.val)|||(2016+b.val)) % 32=a.val|||b.val := by decide +kernel

private theorem sixQuotientScore : ∀ i : Fin 5, ∀ a : Fin 32,
    sixUpperScore i.val a.val=singletonMaskScore (sixLargeSlot i) (2016+a.val) := by
  decide +kernel

/-- Both the closure and every optional-coordinate score survive the
projection of the six-ten-set large upper slice onto five points. -/
theorem sixLarge_quotient_model
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (sh : E.shape=sixLargeShape) :
    let M := (F.image E.f).filter (fun a => a.testBit 5=true)
    let S := M.image (fun a => a%32)
    (∀ a∈M,a=2016+a%32) ∧ (∀ a∈S,a<32) ∧
    (∀ a∈S,∀ b∈S,a|||b∈S) ∧ (∀ a∈sixUpperKnown,a∈S) ∧
    (∀ i : Fin 5, (∑ a∈S, sixUpperScore i.val a)=
      ∑ a∈M, singletonMaskScore (sixLargeSlot i) a) := by
  classical
  let M := (F.image E.f).filter (fun m => m.testBit 5=true)
  let q (a : ℕ) := a%32
  let S := M.image q
  have lift (a : ℕ) (am : a∈M) : a=2016+q a := by
    obtain ⟨ai,m5⟩ := mem_filter.mp am
    obtain ⟨A,aF,rfl⟩ := mem_image.mp ai
    have h : allowsShape 11 sixLargeShape (E.f A)=true := sh ▸ E.allowed A aF
    exact sixQuotientMask_check ⟨E.f A,E.bound A⟩ h m5
  have merged (a : ℕ) (am : a∈M) (b : ℕ) (bm : b∈M) : a|||b∈M := by
    obtain ⟨aI,a5⟩ := mem_filter.mp am
    obtain ⟨bI,_⟩ := mem_filter.mp bm
    obtain ⟨A,aF,rfl⟩ := mem_image.mp aI
    obtain ⟨B,bF,rfl⟩ := mem_image.mp bI
    refine mem_filter.mpr ⟨E.join A B ▸ mem_image_of_mem _ (hu _ aF _ bF),?_⟩
    simp [Nat.testBit_or,a5]
  have small (a : ℕ) : q a<32 := Nat.mod_lt _ (by decide)
  have closure (a : ℕ) (aS : a∈S) (b : ℕ) (bS : b∈S) : a|||b∈S := by
    obtain ⟨u,um,rfl⟩ := mem_image.mp aS
    obtain ⟨v,vm,rfl⟩ := mem_image.mp bS
    refine mem_image.mpr ⟨u|||v,merged u um v vm,?_⟩
    change (u|||v)%32=q u|||q v
    calc
      _ = ((2016+q u)|||(2016+q v))%32 :=
        congrArg₂ (fun a b : ℕ => (a|||b)%32) (lift u um) (lift v vm)
      _ = _ := sixQuotientJoin ⟨q u,small u⟩ ⟨q v,small v⟩
  have known (a : ℕ) (h : a∈sixUpperKnown) : a∈S := by
    obtain ⟨m,b,c⟩ := sixQuotientKnown a h
    refine mem_image.mpr ⟨2016+a,mem_filter.mpr ⟨?_,b⟩,c⟩
    exact E.known (List.mem_toFinset.mpr (sh.symm ▸ m))
  have inj : Set.InjOn q M := by
    intro a am b bm h
    exact (lift a am).trans ((congrArg (fun x => 2016+x) h).trans (lift b bm).symm)
  have cap (a : ℕ) (aS : a∈S) : a<32 := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp aS
    exact small b
  refine ⟨lift,cap,closure,known,?_⟩
  intro i
  change (∑ a∈M.image q, sixUpperScore i.val a) =
    ∑ a∈M, singletonMaskScore (sixLargeSlot i) a
  rw [sum_image inj]
  apply sum_congr rfl
  intro a am
  have qv := sixQuotientScore i ⟨q a,small a⟩
  change sixUpperScore i.val (q a)=singletonMaskScore (sixLargeSlot i) (2016+q a) at qv
  exact qv.trans (congrArg (singletonMaskScore (sixLargeSlot i)) (lift a am).symm)

#print axioms sixLarge_quotient_model
end UnionClosedBoundary.FiniteMask
