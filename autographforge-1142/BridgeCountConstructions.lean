import JoinedRegion
import AttachmentKit

/-! Iterated forks add two certified bridges per step, with a linear order cost. -/
namespace CubicAttachment.BranchAssembly
open Finset SimpleGraph CubicLocalCut BridgeWeight
open scoped Sym2
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure BranchPack where
  V : Type
  finite : Fintype V
  eqDec : DecidableEq V
  graph : SimpleGraph V
  adjDec : DecidableRel graph.Adj
  port : V
  degree : let _ := finite; let _ := eqDec; let _ := adjDec
           ∀ a,graph.degree a=if a=port then 2 else 3
  tri : ∀ a b c,graph.Adj a b→ graph.Adj a c→¬graph.Adj b c
  connected : graph.Connected
  cuts : Finset (Sym2 V)
  certificates : let _ := eqDec; ∀ e∈cuts,EdgeCut graph e

attribute [instance] BranchPack.finite BranchPack.eqDec BranchPack.adjDec

def BranchPack.size (S : BranchPack) : ℕ := Fintype.card S.V
def BranchPack.count (S : BranchPack) : ℕ := S.cuts.card

private theorem kit_connected (K : Kit) : K.G.Connected := by
  have next (a : Fin K.size) : K.G.Reachable a K.port := by
    induction n : K.level a using Nat.strong_induction_on generalizing a with
    | h n ih =>
      by_cases q : a=K.port
      · subst a; exact .rfl
      · obtain ⟨edge,lt⟩ := K.parent_spec a q
        have e : K.G.Adj a (K.parent a) := K.aSymm edge
        exact e.reachable.trans (ih _ (n ▸ lt) _ rfl)
  let _ : Nonempty (Fin K.size) := ⟨K.port⟩
  exact ⟨fun a b=>(next a).trans (next b).symm⟩

def ofKit (K : Kit) (E : Finset (Sym2 (Fin K.size))) (h : ∀ e∈E,EdgeCut K.G e) : BranchPack where
  V := Fin K.size
  finite := inferInstance
  eqDec := inferInstance
  graph := K.G
  adjDec := inferInstance
  port := K.port
  degree := K.deg
  tri := K.aTri
  connected := kit_connected K
  cuts := E
  certificates := h

@[simp] theorem ofKit_size (K : Kit) (E : Finset (Sym2 (Fin K.size)))
    (h : ∀ e∈E,EdgeCut K.G e) : (ofKit K E h).size=K.size := by
  exact Fintype.card_fin _

@[simp] theorem ofKit_count (K : Kit) (E : Finset (Sym2 (Fin K.size)))
    (h : ∀ e∈E,EdgeCut K.G e) : (ofKit K E h).count=E.card := rfl

private theorem cut_extension (A B : BranchPack) :
    ∃ J : Finset (Sym2 (ForkV A.V B.V)), J.card=A.count+2 ∧
      ∀ e∈J, EdgeCut (fork A.graph B.graph A.port B.port) e :=
  extend_cut_family A.graph B.graph A.port B.port A.certificates

noncomputable def grow (A B : BranchPack) : BranchPack where
  V := ForkV A.V B.V
  finite := inferInstance
  eqDec := inferInstance
  graph := fork A.graph B.graph A.port B.port
  adjDec := inferInstance
  port := none
  degree := fork_degree A.graph B.graph A.port B.port A.degree B.degree
  tri := fork_tri A.graph B.graph A.port B.port A.tri B.tri
  connected := fork_connected A.graph B.graph A.port B.port A.connected B.connected
  cuts := (cut_extension A B).choose
  certificates := (cut_extension A B).choose_spec.2

@[simp] theorem grow_size (A B : BranchPack) : (grow A B).size=A.size+B.size+1 := by
  change Fintype.card (Option (A.V ⊕ B.V))=Fintype.card A.V+Fintype.card B.V+1
  rw [Fintype.card_option,Fintype.card_sum]

@[simp] theorem grow_count (A B : BranchPack) : (grow A B).count=A.count+2 :=
  (cut_extension A B).choose_spec.1

noncomputable def iterate (seed small : BranchPack) : ℕ→BranchPack
  | 0 => seed
  | n+1 => grow (iterate seed small n) small

theorem iterate_size (seed small : BranchPack) (n : ℕ) :
    (iterate seed small n).size=seed.size+n*(small.size+1) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate,grow_size,ih]; ring

theorem iterate_count (seed small : BranchPack) (n : ℕ) :
    (iterate seed small n).count=seed.count+2*n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate,grow_count,ih]; omega

structure Realization (n k : ℕ) where
  V : Type
  finite : Fintype V
  eqDec : DecidableEq V
  graph : SimpleGraph V
  adjDec : DecidableRel graph.Adj
  cubic : let _ := finite; let _ := eqDec; let _ := adjDec; ∀ a,graph.degree a=3
  tri : ∀ a b c,graph.Adj a b→ graph.Adj a c→¬graph.Adj b c
  connected : graph.Connected
  region : Finset V
  order : region.card=n
  one : let _ := finite; let _ := eqDec; let _ := adjDec; crossing graph region=1
  marks : Finset (Sym2 V)
  count : marks.card=k
  certified : let _ := eqDec; ∀ e∈marks,Marked graph region e

attribute [instance] Realization.finite Realization.eqDec Realization.adjDec

def close (A B : BranchPack) : Realization A.size A.count where
  V := A.V⊕B.V
  finite := inferInstance
  eqDec := inferInstance
  graph := join A.graph B.graph A.port B.port
  adjDec := inferInstance
  cubic := join_degree A.graph B.graph A.port B.port A.degree B.degree
  tri := join_tri A.graph B.graph A.port B.port A.tri B.tri
  connected := join_connected A.graph B.graph A.port B.port A.connected B.connected
  region := leftSet
  order := left_size
  one := left_exit A.graph B.graph A.port B.port
  marks := A.cuts.map externalEdgeMap
  count := card_map _
  certified := by
    dsimp only
    intro e h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    exact edge_cut_to_mark A.graph B.graph A.port B.port (A.certificates _ ha)

#print axioms iterate_size
#print axioms iterate_count
#print axioms close
end CubicAttachment.BranchAssembly
