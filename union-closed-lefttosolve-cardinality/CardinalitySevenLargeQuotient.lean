import CardinalityElevenSevenLargeBlock
import CardinalitySevenUpperLP

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

private theorem sevenQuotientMask_check : ∀ m : Fin 2048, allowsShape 11 sevenLargeShape m.val=true →
    m.val.testBit 6=true → m.val=1984+m.val%64 := by decide +kernel

private theorem sevenQuotientKnown : ∀ t∈sevenUpperKnown,
    1984+t∈shapeKnown 11 sevenLargeShape ∧ (1984+t).testBit 6=true ∧
      (1984+t)%64=t := by decide +kernel

private theorem sevenQuotientJoin : ∀ a b : Fin 64,
    ((1984+a.val)|||(1984+b.val)) % 64=a.val|||b.val := by decide +kernel

private theorem sevenQuotientScore : ∀ i : Fin 6, ∀ a : Fin 64,
    sevenUpperScore i.val a.val=singletonMaskScore (sevenLargeIndex i.val) (1984+a.val) := by
  decide +kernel

/-- Both the closure and every optional-coordinate score survive the
projection of the seven-ten-set large upper slice onto six points. -/
theorem sevenLarge_mask_quotient_model
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (sh : E.shape=sevenLargeShape) :
    let M := (F.image E.f).filter (fun a => a.testBit 6=true)
    let S := M.image (fun a => a%64)
    (∀ a∈M,a=1984+a%64) ∧ (∀ a∈S,a<64) ∧
    (∀ a∈S,∀ b∈S,a|||b∈S) ∧ (∀ a∈sevenUpperKnown,a∈S) ∧
    (∀ i : Fin 6, (∑ a∈S, sevenUpperScore i.val a)=
      ∑ a∈M, singletonMaskScore (sevenLargeIndex i.val) a) := by
  classical
  let M := (F.image E.f).filter (fun m => m.testBit 6=true)
  let q (a : ℕ) := a%64
  let S := M.image q
  have lift (a : ℕ) (am : a∈M) : a=1984+q a := by
    obtain ⟨ai,m5⟩ := mem_filter.mp am
    obtain ⟨A,aF,rfl⟩ := mem_image.mp ai
    have h : allowsShape 11 sevenLargeShape (E.f A)=true := sh ▸ E.allowed A aF
    exact sevenQuotientMask_check ⟨E.f A,E.bound A⟩ h m5
  have merged (a : ℕ) (am : a∈M) (b : ℕ) (bm : b∈M) : a|||b∈M := by
    obtain ⟨aI,a5⟩ := mem_filter.mp am
    obtain ⟨bI,_⟩ := mem_filter.mp bm
    obtain ⟨A,aF,rfl⟩ := mem_image.mp aI
    obtain ⟨B,bF,rfl⟩ := mem_image.mp bI
    refine mem_filter.mpr ⟨E.join A B ▸ mem_image_of_mem _ (hu _ aF _ bF),?_⟩
    simp [Nat.testBit_or,a5]
  have small (a : ℕ) : q a<64 := Nat.mod_lt _ (by decide)
  have closure (a : ℕ) (aS : a∈S) (b : ℕ) (bS : b∈S) : a|||b∈S := by
    obtain ⟨u,um,rfl⟩ := mem_image.mp aS
    obtain ⟨v,vm,rfl⟩ := mem_image.mp bS
    refine mem_image.mpr ⟨u|||v,merged u um v vm,?_⟩
    change (u|||v)%64=q u|||q v
    calc
      _ = ((1984+q u)|||(1984+q v))%64 :=
        congrArg₂ (fun a b : ℕ => (a|||b)%64) (lift u um) (lift v vm)
      _ = _ := sevenQuotientJoin ⟨q u,small u⟩ ⟨q v,small v⟩
  have known (a : ℕ) (h : a∈sevenUpperKnown) : a∈S := by
    obtain ⟨m,b,c⟩ := sevenQuotientKnown a h
    refine mem_image.mpr ⟨1984+a,mem_filter.mpr ⟨?_,b⟩,c⟩
    exact E.known (List.mem_toFinset.mpr (sh.symm ▸ m))
  have inj : Set.InjOn q M := by
    intro a am b bm h
    exact (lift a am).trans ((congrArg (fun x => 1984+x) h).trans (lift b bm).symm)
  have cap (a : ℕ) (aS : a∈S) : a<64 := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp aS
    exact small b
  refine ⟨lift,cap,closure,known,?_⟩
  intro i
  change (∑ a∈M.image q, sevenUpperScore i.val a) =
    ∑ a∈M, singletonMaskScore (sevenLargeIndex i.val) a
  rw [sum_image inj]
  apply sum_congr rfl
  intro a am
  have qv := sevenQuotientScore i ⟨q a,small a⟩
  change sevenUpperScore i.val (q a)=singletonMaskScore (sevenLargeIndex i.val) (1984+q a) at qv
  exact qv.trans (congrArg (singletonMaskScore (sevenLargeIndex i.val)) (lift a am).symm)

#print axioms sevenLarge_mask_quotient_model
end UnionClosedBoundary.FiniteMask
