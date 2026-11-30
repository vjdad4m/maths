import CardinalityPointTraceDecomposition

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Actual containment is not necessary: a distinct present member
can pay a missing member whenever its rank is at least one larger. -/
theorem score_nonnegative_of_rank_completion
    (F : Finset (Finset V)) (x : V) (complete : Finset V→Finset V)
    (fits : ∀ A∈F,x∉A → complete A∈F ∧ x∈complete A ∧ A.card+1≤(complete A).card)
    (inj : ∀ A∈F,∀ B∈F,x∉A → x∉B → complete A=complete B → A=B) :
    0≤score F x := by
  classical
  apply (score_nonneg_iff F x).mpr
  let D := F.filter (fun A => x∉A)
  let Y := F.filter (fun A => x∈A)
  have one : Set.InjOn complete (↑D : Set (Finset V)) := by
    intro A a B b eq
    obtain ⟨aF,ax⟩ := mem_filter.mp a
    obtain ⟨bF,bx⟩ := mem_filter.mp b
    exact inj A aF B bF ax bx eq
  have yes : D.image complete⊆Y := by
    intro A a
    obtain ⟨D,d,rfl⟩ := mem_image.mp a
    obtain ⟨dF,dx⟩ := mem_filter.mp d
    obtain ⟨f,p,_⟩ := fits D dF dx
    exact mem_filter.mpr ⟨f,p⟩
  change (∑ A∈D,(A.card+1))≤∑ A∈Y,A.card
  calc
    _ ≤ ∑ A∈D,(complete A).card := sum_le_sum (fun A a => (fits A (mem_filter.mp a).1 (mem_filter.mp a).2).2.2)
    _ = ∑ A∈D.image complete,A.card := (sum_image one).symm
    _ ≤ _ := sum_le_sum_of_subset yes

private theorem normalized_trace
    (F : Finset (Finset V)) (T R P : Finset V)
    (p : P∈pointTraceFamily F T R) :
    R∪P∈F ∧ (R∪P)\T=R ∧ (R∪P)∩T=P ∧ (R∪P).card=R.card+P.card := by
  obtain ⟨A,a,eq⟩ := mem_image.mp p
  obtain ⟨aF,ex⟩ := mem_filter.mp a
  subst R
  subst P
  rw [sdiff_union_inter]
  exact ⟨aF,rfl,rfl,(card_sdiff_add_card_inter A T).symm⟩

/-- The exterior may move to any distinct exterior containing the
chosen point. Its traces may be relabelled or even shrink, so long
as total rank grows and both levels of the assignment are injective. -/
theorem score_nonnegative_of_two_level_transport
    (F : Finset (Finset V)) (T : Finset V) (x : V) (_xT : x∉T)
    (move : Finset V→Finset V) (relab : Finset V→Finset V→Finset V)
    (toX : ∀ R∈F.image (fun A => A\T), x∉R → x∈move R)
    (outer : ∀ R∈F.image (fun A => A\T),∀ S∈F.image (fun A => A\T),
      x∉R → x∉S → move R=move S → R=S)
    (pres : ∀ R∈F.image (fun A => A\T), x∉R →
      ∀ P∈pointTraceFamily F T R,
        relab R P∈pointTraceFamily F T (move R) ∧
        R.card+P.card+1≤(move R).card+(relab R P).card)
    (inner : ∀ R∈F.image (fun A => A\T), x∉R →
      ∀ P∈pointTraceFamily F T R,∀ Q∈pointTraceFamily F T R, relab R P=relab R Q → P=Q) :
    0≤score F x := by
  classical
  let complete (A : Finset V) := move (A\T)∪relab (A\T) (A∩T)
  have miss (A : Finset V) (h : x∉A) : x∉A\T := fun m => h (mem_sdiff.mp m).1
  have trace (A : Finset V) (a : A∈F) :
      A∩T∈pointTraceFamily F T (A\T) :=
    mem_image.mpr ⟨A,mem_filter.mpr ⟨a,rfl⟩,rfl⟩
  have data (A : Finset V) (a : A∈F) (ax : x∉A) :=
    pres (A\T) (mem_image_of_mem _ a) (miss A ax) (A∩T) (trace A a)
  have shape (A : Finset V) (a : A∈F) (ax : x∉A) :=
    normalized_trace F T (move (A\T)) (relab (A\T) (A∩T)) (data A a ax).1
  refine score_nonnegative_of_rank_completion F x complete ?_ ?_
  · intro A a ax
    obtain ⟨mem,_,_,sz⟩ := shape A a ax
    refine ⟨mem,mem_union_left _ (toX _ (mem_image_of_mem _ a) (miss A ax)),?_⟩
    calc
      A.card+1 = (A\T).card+(A∩T).card+1 := by rw [card_sdiff_add_card_inter]
      _ ≤ (move (A\T)).card+(relab (A\T) (A∩T)).card := (data A a ax).2
      _ = (complete A).card := sz.symm
  · intro A a B b ax bx eq
    have h := shape A a ax
    have j := shape B b bx
    have er : move (A\T)=move (B\T) := h.2.1.symm.trans ((congrArg (fun C : Finset V => C\T) eq).trans j.2.1)
    have ex := outer (A\T) (mem_image_of_mem _ a) (B\T) (mem_image_of_mem _ b) (miss A ax) (miss B bx) er
    have ei : relab (A\T) (A∩T)=relab (B\T) (B∩T) := h.2.2.1.symm.trans ((congrArg (fun C : Finset V => C∩T) eq).trans j.2.2.1)
    have tied : B∩T∈pointTraceFamily F T (A\T) := ex.symm ▸ trace B b
    have rankEq : A∩T=B∩T := inner _ (mem_image_of_mem _ a) (miss A ax)
      _ (trace A a) _ tied (ei.trans (congrArg (fun R => relab R (B∩T)) ex.symm))
    calc
      A = (A\T)∪(A∩T) := (sdiff_union_inter A T).symm
      _ = (B\T)∪(B∩T) := by rw [ex,rankEq]
      _ = B := sdiff_union_inter B T

#print axioms score_nonnegative_of_rank_completion
#print axioms score_nonnegative_of_two_level_transport
end UnionClosedBoundary
