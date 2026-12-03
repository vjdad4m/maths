import ForkBridgeCertificates

/-! Closing two one-port components with a bridge creates an ambient witness. -/
namespace CubicAttachment.BranchAssembly
open Finset SimpleGraph CubicLocalCut BridgeShore BridgeWeight
open scoped Sym2
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable (G : SimpleGraph U) (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (p : U) (q : V)

def inLeft : U ↪ U⊕V := ⟨Sum.inl,Sum.inl_injective⟩
def leftSet : Finset (U⊕V) := univ.map (inLeft (V:=V))

@[simp] theorem left_in (x : U) : Sum.inl x∈leftSet (U:=U) (V:=V) := by
  exact mem_map.mpr ⟨x,mem_univ _,rfl⟩

@[simp] theorem right_out (x : V) : Sum.inr x∉leftSet (U:=U) (V:=V) := by
  intro h
  obtain ⟨a,_,e⟩ := mem_map.mp h
  change Sum.inl a=Sum.inr x at e
  contradiction

theorem left_size : (leftSet (U:=U) (V:=V)).card=Fintype.card U := by simp [leftSet]

theorem left_exit : crossing (join G H p q) (leftSet (U:=U) (V:=V))=1 := by
  let A := leftSet (U:=U) (V:=V)
  have K : exitPairs (join G H p q) A={(Sum.inl p,Sum.inr q)} := by
    ext x
    obtain ⟨a,b⟩ := x
    rw [mem_exitPairs,mem_singleton,Prod.mk.injEq]
    rcases a with a|a <;> rcases b with b|b <;>
      simp [A,join,joinedAdj]
  rw [←exit_count,K,card_singleton]

def leftNode (x : U) : (leftSet (U:=U) (V:=V) : Set (U⊕V)) :=
  ⟨Sum.inl x,left_in x⟩

noncomputable def leftEquiv : U ≃ (leftSet (U:=U) (V:=V) : Set (U⊕V)) :=
  Equiv.ofBijective leftNode ⟨
    fun _ _ e=>Sum.inl.inj (congrArg (fun z : ↥(leftSet (U:=U) (V:=V) : Set (U⊕V))=>z.val) e),
    fun z=>by
      obtain ⟨a,_,e⟩ := mem_map.mp z.prop
      exact ⟨a,Subtype.ext e⟩⟩

noncomputable def leftIso : G ≃g (join G H p q).induce (leftSet (U:=U) (V:=V) : Set (U⊕V)) where
  toEquiv := leftEquiv
  map_rel_iff' := by intro a b; rfl

def externalEdgeMap : Sym2 U ↪ Sym2 (U⊕V) :=
  ⟨Sym2.map inLeft,Sym2.map.injective inLeft.injective⟩

theorem edge_cut_to_mark {e : Sym2 U} (cut : EdgeCut G e) :
    Marked (join G H p q) (leftSet (U:=U) (V:=V)) (externalEdgeMap (V:=V) e) := by
  obtain ⟨u,v,rfl,adj,c,d,only⟩ := cut
  let A := leftSet (U:=U) (V:=V)
  let F := leftIso G H p q
  let M (a : (A : Set (U⊕V))) := c (F.symm a)
  have uM : M (F u)=c u := congrArg c (F.symm_apply_apply u)
  have vM : M (F v)=c v := congrArg c (F.symm_apply_apply v)
  have neq : M (F u)≠M (F v) := by rwa [uM,vM]
  have only' : ∀ a b,( (join G H p q).induce (A : Set (U⊕V))).Adj a b→
      M a≠M b→s(a,b)=s(F u,F v) := by
    intro a b ab ne
    have h := only (F.symm a) (F.symm b) (F.symm.map_rel_iff.mpr ab) ne
    have g := congrArg (Sym2.map F) h
    simpa only [Sym2.map_mk,F.apply_symm_apply] using g
  exact ⟨F u,F v,F.map_rel_iff.mpr adj,cut_isBridge M neq only',rfl⟩

theorem family_to_marks {L : Finset (Sym2 U)} (cuts : ∀ e∈L,EdgeCut G e) :
    ∃ E : Finset (Sym2 (U⊕V)), E.card=L.card ∧
      ∀ e∈E,Marked (join G H p q) (leftSet (U:=U) (V:=V)) e := by
  refine ⟨L.map (externalEdgeMap (V:=V)),card_map _,?_⟩
  intro e mem
  obtain ⟨a,al,rfl⟩ := mem_map.mp mem
  exact edge_cut_to_mark G H p q (cuts a al)

#print axioms left_exit
#print axioms family_to_marks
end CubicAttachment.BranchAssembly
