import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A connected quotient after deleting and contracting connected components. -/
namespace CubicCutQuotient
open Finset SimpleGraph
open scoped Sym2

variable {V W : Type*} [Fintype V] [Fintype W]

def Collapse (G : SimpleGraph V) (f : V → W) : SimpleGraph W where
  Adj a b := a≠b ∧ ∃ x y,G.Adj x y ∧ f x=a ∧ f y=b
  symm := ⟨by rintro a b ⟨hn,x,y,e,rfl,rfl⟩; exact ⟨hn.symm,y,x,e.symm,rfl,rfl⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

omit [Fintype V] [Fintype W] in
private theorem collapse_reachable {G : SimpleGraph V} (f : V→W) {a b : V}
    (p : G.Walk a b) : (Collapse G f).Reachable (f a) (f b) := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v w e _ ih =>
    by_cases h : f u = f v
    · exact h ▸ ih
    · have he : (Collapse G f).Adj (f u) (f v) := ⟨h,u,v,e,rfl,rfl⟩
      exact he.reachable.trans ih

omit [Fintype V] [Fintype W] in
theorem collapse_connected {G : SimpleGraph V} (cg : G.Connected) {f : V→W}
    (surj : Function.Surjective f) : (Collapse G f).Connected := by
  obtain ⟨x⟩ := cg.nonempty
  have : Nonempty W := ⟨f x⟩
  constructor
  intro u v
  obtain ⟨a,rfl⟩ := surj u
  obtain ⟨b,rfl⟩ := surj v
  exact collapse_reachable f (cg a b).some

theorem collapse_edge_card_le {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (f : V→W)
    (S : Finset V) (touch : ∀ {a b}, G.Adj a b → f a≠f b → a∈S ∨ b∈S)
    (deg : ∀ v∈S, G.degree v≤3) :
    Nat.card (Collapse G f).edgeSet ≤ 3*S.card := by
  classical
  let Q := Collapse G f
  let A := S.biUnion (fun v=>G.incidenceFinset v)
  have hAQ : Q.edgeFinset ⊆ A.image (Sym2.map f) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hn,a,b,ab,fa,fb⟩ := Q.mem_edgeFinset.mp he
      have hAb : s(a,b)∈A := by
        have qab : s(a,b)∈G.edgeFinset := G.mem_edgeFinset.mpr ab
        rcases touch ab (by simpa only [fa,fb] using hn) with ha|hb
        · exact mem_biUnion.mpr ⟨a,ha,by rw [G.incidenceFinset_eq_filter]; simp [qab,Sym2.mem_iff]⟩
        · exact mem_biUnion.mpr ⟨b,hb,by rw [G.incidenceFinset_eq_filter]; simp [qab,Sym2.mem_iff]⟩
      exact mem_image.mpr ⟨s(a,b),hAb,by simp [Sym2.map_mk,fa,fb]⟩
  have cardA : A.card≤S.card*3 :=
    card_biUnion_le_card_mul S (fun v=>G.incidenceFinset v) 3 (fun v hv=>by rw [G.card_incidenceFinset_eq_degree]; exact deg v hv)
  have q := (card_le_card hAQ).trans (card_image_le.trans cardA)
  have b : Nat.card Q.edgeSet=Q.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]
  change Nat.card Q.edgeSet≤_
  rw [b]
  simpa [Nat.mul_comm] using q

theorem collapse_card_le {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (cg : G.Connected) {f : V→W} (surj : Function.Surjective f)
    (S : Finset V) (touch : ∀ {a b}, G.Adj a b → f a≠f b → a∈S ∨ b∈S)
    (deg : ∀ v∈S, G.degree v≤3) :
    Fintype.card W ≤ 3*S.card+1 := by
  have cut := (collapse_connected cg surj).card_vert_le_card_edgeSet_add_one
  have E := collapse_edge_card_le f S touch deg
  rw [Nat.card_eq_fintype_card] at cut
  omega

variable {G : SimpleGraph V}
abbrev Deleted (G : SimpleGraph V) (S : Set V) := (⊤ : G.Subgraph).deleteVerts S
abbrev Quot (G : SimpleGraph V) (S : Set V) := S ⊕ (Deleted G S).coe.ConnectedComponent

noncomputable def cutMap (G : SimpleGraph V) (S : Set V) (v : V) : Quot G S := by
  classical
  exact if h : v∈S then .inl ⟨v,h⟩ else .inr ((Deleted G S).coe.connectedComponentMk ⟨v,⟨by simp,h⟩⟩)

omit [Fintype V] in
theorem cutMap_surjective (G : SimpleGraph V) (S : Set V) : Function.Surjective (cutMap G S) := by
  classical
  rintro (⟨v,h⟩|c)
  · exact ⟨v,by simp [cutMap,h]⟩
  · obtain ⟨⟨v,hv⟩,rfl⟩ := (Quot.mk_surjective c : ∃ v, (Deleted G S).coe.connectedComponentMk v=c)
    have h := hv.2
    exact ⟨v,by simp [cutMap,h,SimpleGraph.connectedComponentMk]⟩

omit [Fintype V] in
theorem cutMap_touch (S : Set V) {a b : V} (adj : G.Adj a b)
    (ne : cutMap G S a ≠ cutMap G S b) : a∈S ∨ b∈S := by
  classical
  by_contra! h
  obtain ⟨ha,hb⟩ := h
  have e : (Deleted G S).coe.Adj
      ⟨a,⟨by simp,ha⟩⟩
      ⟨b,⟨by simp,hb⟩⟩ := by
    change (Deleted G S).Adj a b
    simp [ha,hb,adj]
  exact ne (by simpa [cutMap,ha,hb,ConnectedComponent.eq] using e.reachable)

theorem component_count {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (cg : G.Connected) (S : Set V) (deg : ∀ v∈S,G.degree v≤3) :
    S.ncard + Nat.card (Deleted G S).coe.ConnectedComponent ≤ 3*S.ncard+1 := by
  classical
  let : Fintype S := Fintype.ofFinite _
  let : Fintype (Deleted G S).coe.ConnectedComponent := Fintype.ofFinite _
  have h := collapse_card_le cg (cutMap_surjective G S) S.toFinset
    (fun {a b} e ne=>by simpa using (cutMap_touch (G:=G) S (a:=a) (b:=b) e ne))
    (by simpa using deg)
  simpa [Fintype.card_sum,Set.toFinset_card,Nat.card_eq_fintype_card,Set.ncard_eq_toFinset_card] using h

theorem cut_tree {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    (cg : G.Connected) (S : Set V) (deg : ∀ v∈S,G.degree v≤3)
    (sat : S.ncard + Nat.card (Deleted G S).coe.ConnectedComponent = 3*S.ncard+1) :
    (Collapse G (cutMap G S)).IsTree := by
  classical
  let : Fintype S := Fintype.ofFinite _
  let : Fintype (Deleted G S).coe.ConnectedComponent := Fintype.ofFinite _
  have E := collapse_edge_card_le (cutMap G S) S.toFinset
    (fun {a b} e ne=>by simpa using (cutMap_touch (G:=G) S (a:=a) (b:=b) e ne))
    (by simpa using deg)
  rw [Set.toFinset_card] at E
  have ES : Fintype.card S=S.ncard := (Nat.card_eq_fintype_card).symm.trans (Nat.card_coe_set_eq S)
  rw [ES] at E
  have C := collapse_connected cg (cutMap_surjective G S)
  have L := C.card_vert_le_card_edgeSet_add_one
  have N : Nat.card (Quot G S) = 3*S.ncard+1 := by
    rw [Nat.card_sum,Nat.card_coe_set_eq,sat]
  rw [N] at L
  exact isTree_iff_connected_and_card.mpr ⟨C,by rw [N]; omega⟩

#print axioms cut_tree
#print axioms component_count
end CubicCutQuotient
