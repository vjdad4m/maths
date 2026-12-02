import CographPSD
import ChordalRestrained
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! An arbitrary k-forcing set must meet all but k branches at every
vertex of a forest. -/
namespace ForestDegree
open Finset SimpleGraph CographPSD
open scoped Sym2

variable {V : Type*}

private def apart (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj a b := a≠v ∧ b≠v ∧ G.Adj a b
  symm := ⟨fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h=>G.loopless.irrefl _ h.2.2⟩

private theorem avoid_root {G : SimpleGraph V} {v a b : V} (ha : a≠v)
    (h : (apart G v).Reachable a b) : b≠v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | @cons a x b e _ ih =>
    exact ih e.2.1

private theorem untouched_distinct {G : SimpleGraph V} (acyc : G.IsAcyclic)
    {v a b : V} (ea : G.Adj v a) (eb : G.Adj v b)
    (h : (apart G v).Reachable a b) : a=b := by
  by_contra hn
  let H := G.deleteEdges {s(v,a)}
  have sub : apart G v≤H := by
    intro x y he
    have e : x≠v ∧ y≠v ∧ G.Adj x y := he
    apply deleteEdges_adj.mpr
    refine ⟨e.2.2,?_⟩
    intro hs
    have q : s(x,y)=s(v,a) := hs
    have hx : v∈s(x,y) := q.symm ▸ (Sym2.mem_iff.mpr (Or.inl rfl) : v∈s(v,a))
    exact (Sym2.mem_iff.mp hx).elim (fun z=>e.1 z.symm) (fun z=>e.2.1 z.symm)
  have bv : H.Adj b v := by
    apply deleteEdges_adj.mpr
    refine ⟨eb.symm,?_⟩
    intro hs
    have q : s(b,v)=s(v,a) := hs
    have hx : a∈s(b,v) := q.symm ▸ (Sym2.mem_iff.mpr (Or.inr rfl) : a∈s(v,a))
    exact (Sym2.mem_iff.mp hx).elim hn ea.ne.symm
  have br : G.IsBridge s(v,a) := (isAcyclic_iff_forall_adj_isBridge.mp acyc) ea
  exact br ((h.mono sub).trans bv.reachable).symm

variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem branch_bound (hf : G.IsAcyclic) {k : ℕ} {S : Finset V}
    (hs : Forces G k S) (v : V) : G.degree v≤S.card+k := by
  classical
  let H := apart G v
  let N := G.neighborFinset v
  let T (a : V) : Prop := ∃ x∈S,H.Reachable a x
  let good := N.filter T
  let bad := N.filter (fun a=>¬T a)
  have part : good.card+bad.card=N.card := card_filter_add_card_filter_not T
  have count_good : good.card≤S.card := by
    have each (a : good) : ∃ x : S,H.Reachable a.val x.val := by
      obtain ⟨x,hx,e⟩ := (mem_filter.mp a.prop).2
      exact ⟨⟨x,hx⟩,e⟩
    choose f fH using each
    have inj : Function.Injective f := by
      intro a b eq
      apply Subtype.ext
      apply untouched_distinct hf
        ((G.mem_neighborFinset v a.val).mp (mem_filter.mp a.prop).1)
        ((G.mem_neighborFinset v b.val).mp (mem_filter.mp b.prop).1)
      exact (fH a).trans (eq ▸ (fH b).symm)
    simpa using Fintype.card_le_of_injective f inj
  have count_bad : bad.card≤k := by
    by_contra! h
    let W := (univ : Finset V).filter fun x=>∃ a∈bad,H.Reachable a x
    let X := (univ : Finset V)\W
    have Sn : S⊆X := by
      intro x hx
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro wx
      obtain ⟨a,ha,e⟩ := (mem_filter.mp wx).2
      exact (mem_filter.mp ha).2 ⟨x,hx,e⟩
    have away (x : V) (hx : x∈W) : x≠v := by
      obtain ⟨a,ha,e⟩ := (mem_filter.mp hx).2
      exact avoid_root ((G.mem_neighborFinset v a).mp (mem_filter.mp ha).1).ne.symm e
    have few (a : V) (ha : a∈bad) : a∈W := mem_filter.mpr ⟨mem_univ _,a,ha,Reachable.rfl⟩
    have stable : Stable G k X := by
      intro x xX hsize y ny
      by_contra yn
      have yw : y∈W := by
        by_contra no
        exact yn (mem_sdiff.mpr ⟨mem_univ _,no⟩)
      have xy := (G.mem_neighborFinset x y).mp ny
      by_cases eq : x=v
      · subst x
        have sub : bad⊆(G.neighborFinset v)\X := by
          intro a ha
          exact mem_sdiff.mpr ⟨(mem_filter.mp ha).1,fun xa=>(mem_sdiff.mp xa).2 (few a ha)⟩
        exact (not_le_of_gt h) ((card_le_card sub).trans hsize)
      · obtain ⟨a,ha,ar⟩ := (mem_filter.mp yw).2
        have ey : H.Adj y x := ⟨away y yw,eq,xy.symm⟩
        have xw : x∈W := mem_filter.mpr ⟨mem_univ _,a,ha,ar.trans ey.reachable⟩
        exact (mem_sdiff.mp xX).2 xw
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<bad.card)
    have hX := hs X Sn stable
    exact (mem_sdiff.mp (hX.symm ▸ mem_univ a)).2 (few a ha)
  change _ ≤ S.card+k
  rw [←card_neighborFinset_eq_degree]
  change N.card≤S.card+k
  omega

theorem forest_max_degree (k : ℕ) (acyc : G.IsAcyclic) :
    G.maxDegree≤forcingNumber G k+k := by
  apply G.maxDegree_le_of_forall_degree_le
  intro v
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ Forces G k S}
  have H : Fintype.card V∈A := ⟨univ,card_univ,fun X sub _=>eq_univ_of_forall
    fun a=>sub (mem_univ a)⟩
  obtain ⟨S,hS,h⟩ := Nat.sInf_mem (s:=A) ⟨_,H⟩
  change S.card=forcingNumber G k at hS
  exact hS ▸ branch_bound G acyc h v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem bipartite_chordal_acyclic (bip : G.IsBipartite)
    (ch : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) : G.IsAcyclic := by
  obtain ⟨c⟩ := bip
  have noTri {a b d : V} (e : G.Adj a b) (f : G.Adj a d) (g : G.Adj b d) : False := by
    have ea := c.valid e
    have eb := c.valid f
    have ec := c.valid g
    have ea' : (c a).val≠(c b).val := fun h=>ea (Fin.ext h)
    have eb' : (c a).val≠(c d).val := fun h=>eb (Fin.ext h)
    have ec' : (c b).val≠(c d).val := fun h=>ec (Fin.ext h)
    have A := (c a).isLt
    have B := (c b).isLt
    have C := (c d).isLt
    omega
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v e
  by_contra no
  obtain ⟨z,a,b⟩ := ChordalRestrained.triangle_of_nonbridge
    (ChordalRestrained.chordal_of_no_induced ch) e no
  exact noTri e a b

theorem normalized_480 (bip : G.IsBipartite)
    (ch : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) : G.maxDegree≤forcingNumber G 2+2 :=
  forest_max_degree G 2 (bipartite_chordal_acyclic G bip ch)

theorem normalized_541 (bip : G.IsBipartite)
    (ch : ∀ n : ℕ,IsEmpty (cycleGraph (n+4) ↪g G)) : G.maxDegree≤forcingNumber G 1+1 :=
  forest_max_degree G 1 (bipartite_chordal_acyclic G bip ch)

theorem normalized_482 (tree : G.IsTree) : G.maxDegree-2≤forcingNumber G 2 := by
  have h := forest_max_degree G 2 tree.isAcyclic
  omega

#print axioms branch_bound
#print axioms forest_max_degree
#print axioms normalized_480
#print axioms normalized_482
#print axioms normalized_541
end ForestDegree
