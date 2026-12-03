import TwentyOneTwoBridgeLinks

/-! Transport a three-cell rooted splice along the three local isomorphisms. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {A a b c : Finset V}

theorem Partition.subA (P : Partition A a b c) : a⊆A :=
  fun _ h=>P.cover ▸ mem_union_left _ (mem_union_left _ h)
theorem Partition.subB (P : Partition A a b c) : b⊆A :=
  fun _ h=>P.cover ▸ mem_union_left _ (mem_union_right _ h)
theorem Partition.subC (P : Partition A a b c) : c⊆A :=
  fun _ h=>P.cover ▸ mem_union_right _ h

private def incl (P : Partition A a b c) :
    ((a : Set V) ⊕ ((b : Set V) ⊕ (c : Set V))) → (A : Set V)
  | .inl x => ⟨x.val,P.subA x.prop⟩
  | .inr (.inl x) => ⟨x.val,P.subB x.prop⟩
  | .inr (.inr x) => ⟨x.val,P.subC x.prop⟩

private theorem incl_inj (P : Partition A a b c) : Function.Injective (incl P) := by
  rintro (x|(x|x)) (y|(y|y)) h
  all_goals have e : x.val=y.val := congrArg (fun z : (A : Set V) => z.val) h
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact ((Finset.disjoint_left.mp P.ab) x.prop (e.symm ▸ y.prop)).elim
  · exact ((Finset.disjoint_left.mp P.ac) x.prop (e.symm ▸ y.prop)).elim
  · exact ((Finset.disjoint_left.mp P.ab) (e.symm ▸ y.prop) x.prop).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext e)
  · exact ((Finset.disjoint_left.mp P.bc) x.prop (e.symm ▸ y.prop)).elim
  · exact ((Finset.disjoint_left.mp P.ac) (e.symm ▸ y.prop) x.prop).elim
  · exact ((Finset.disjoint_left.mp P.bc) (e.symm ▸ y.prop) x.prop).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext e)

private theorem incl_surj (P : Partition A a b c) : Function.Surjective (incl P) := by
  intro x
  have h : x.val∈a∪b∪c := (congrArg (fun T : Finset V=>x.val∈T) P.cover).mp x.prop
  rcases mem_union.mp h with k|k
  · rcases mem_union.mp k with p|p
    · exact ⟨.inl ⟨x.val,p⟩,Subtype.ext rfl⟩
    · exact ⟨.inr (.inl ⟨x.val,p⟩),Subtype.ext rfl⟩
  · exact ⟨.inr (.inr ⟨x.val,k⟩),Subtype.ext rfl⟩

/-- The target coordinates of each cell are supplied by a sum equivalence. -/
theorem glue_three (P : Partition A a b c)
    {L M R W : Type*} (target : SimpleGraph W) (slots : L ⊕ (M ⊕ R) ≃ W)
    {X : SimpleGraph L} {Y : SimpleGraph M} {Z : SimpleGraph R}
    (F : G.induce (a : Set V) ≃g X) (J : G.induce (b : Set V) ≃g Y)
    (K : G.induce (c : Set V) ≃g Z)
    (lx : ∀ u v,target.Adj (slots (.inl u)) (slots (.inl v)) ↔ X.Adj u v)
    (mx : ∀ u v,target.Adj (slots (.inr (.inl u))) (slots (.inr (.inl v))) ↔ Y.Adj u v)
    (rx : ∀ u v,target.Adj (slots (.inr (.inr u))) (slots (.inr (.inr v))) ↔ Z.Adj u v)
    (lm : ∀ (x : (a : Set V)) (y : (b : Set V)),
      target.Adj (slots (.inl (F x))) (slots (.inr (.inl (J y)))) ↔ G.Adj x.val y.val)
    (lr : ∀ (x : (a : Set V)) (y : (c : Set V)),
      target.Adj (slots (.inl (F x))) (slots (.inr (.inr (K y)))) ↔ G.Adj x.val y.val)
    (mr : ∀ (x : (b : Set V)) (y : (c : Set V)),
      target.Adj (slots (.inr (.inl (J x)))) (slots (.inr (.inr (K y)))) ↔ G.Adj x.val y.val) :
    Nonempty (G.induce (A : Set V) ≃g target) := by
  let E := Equiv.ofBijective (incl P) ⟨incl_inj P,incl_surj P⟩
  let Q := Equiv.sumCongr F.toEquiv (Equiv.sumCongr J.toEquiv K.toEquiv)
  let H := G.induce (A : Set V)
  let iso := (E.symm.trans Q).trans slots
  have ev (x) : iso (incl P x)=slots (Q x) := by
    change slots (Q (E.symm (E x)))=_
    rw [E.symm_apply_apply]
  refine ⟨{toEquiv:=iso,map_rel_iff' := ?_}⟩
  intro x y
  obtain ⟨u,rfl⟩ := incl_surj P x
  obtain ⟨v,rfl⟩ := incl_surj P y
  rw [ev,ev]
  rcases u with u|(u|u) <;> rcases v with v|(v|v)
  · exact (lx (F u) (F v)).trans F.map_rel_iff
  · exact lm u v
  · exact lr u v
  · exact ((target.adj_comm _ _).trans (lm v u)).trans (G.adj_comm _ _)
  · exact (mx (J u) (J v)).trans J.map_rel_iff
  · exact mr u v
  · exact ((target.adj_comm _ _).trans (lr v u)).trans (G.adj_comm _ _)
  · exact ((target.adj_comm _ _).trans (mr v u)).trans (G.adj_comm _ _)
  · exact (rx (K u) (K v)).trans K.map_rel_iff

#print axioms glue_three
end CubicAttachment.BridgeWeight
