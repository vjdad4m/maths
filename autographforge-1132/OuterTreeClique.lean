import CliqueCoverEdgeCover
import OuterCycle
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Outer-connected domination gives a clique cover of no greater
size in an arbitrary forest, with no bound on maximum degree. -/
namespace OuterTreeClique
set_option linter.unusedSimpArgs false
open Finset SimpleGraph OuterCycle
open CubicAttachment.CliqueCoverEdgeCover

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
private theorem distinct_neighbors_of_component (acyc : G.IsAcyclic) {S : Finset V}
    (conn : (G.induce ((outside S : Finset V) : Set V)).Connected)
    {u : V} (hu : u∈S) {a b : outside S} (ha : G.Adj u a.val) (hb : G.Adj u b.val) :
    a=b := by
  by_contra ne
  have ab : a.val≠b.val := fun e=>ne (Subtype.ext e)
  let W := ((outside S : Finset V) : Set V)
  let Q : G.induce W ↪g G := SimpleGraph.Embedding.induce W
  let p := (conn a b).some.toPath
  let q : G.Path a.val b.val := p.map Q.toHom Q.injective
  let r : G.Walk a.val b.val := .cons ha.symm (.cons hb .nil)
  have simple : r.IsPath := by
    rw [Walk.isPath_def]
    simp [r,ha.ne,ha.ne.symm,hb.ne,hb.ne.symm,ab]
  have eq := (acyc.subsingleton_path a.val b.val).elim q ⟨r,simple⟩
  have belongs : u∈r.support := by simp [r]
  have e : q.val=r := congrArg Subtype.val eq
  rw [←e] at belongs
  change u∈(p.val.map Q.toHom).support at belongs
  rw [Walk.support_map,List.mem_map] at belongs
  obtain ⟨x,_,xu⟩ := belongs
  change x.val=u at xu
  exact (mem_sdiff.mp x.prop).2 (xu.symm ▸ hu)

omit [DecidableRel G.Adj] in
theorem outer_injection (acyc : G.IsAcyclic) {S : Finset V} (h : OuterDominates G S) :
    ∃ f : outside S→S,Function.Injective f ∧ ∀ x,G.Adj (f x).val x.val := by
  classical
  have pick (x : outside S) : ∃ t : S,G.Adj t.val x.val := by
    obtain ⟨y,hy,xy⟩ := h.1 x.val (mem_sdiff.mp x.prop).2
    exact ⟨⟨y,hy⟩,xy.symm⟩
  choose f hf using pick
  refine ⟨f,?_,hf⟩
  intro a b eq
  have hb : G.Adj (f a).val b.val := eq.symm ▸ hf b
  exact distinct_neighbors_of_component G acyc h.2 (f a).prop (hf a) hb

omit [DecidableRel G.Adj] in
theorem outer_clique_cover (acyc : G.IsAcyclic) {S : Finset V} (h : OuterDominates G S) :
    ∃ C : Finset (Finset V),RainbowClique.CliqueCover G C ∧ C.card≤S.card := by
  classical
  obtain ⟨f,inj,hf⟩ := outer_injection G acyc h
  let B (z : S) : Finset V :=
    if e : ∃ x : outside S,f x=z then {z.val,(Classical.choose e).val} else {z.val}
  let C := S.attach.image B
  have cover (x : V) : ∃ T∈C,x∈T := by
    by_cases inside : x∈S
    · let z : S := ⟨x,inside⟩
      refine ⟨B z,mem_image_of_mem _ (mem_attach _ _),?_⟩
      unfold B
      split <;> simp [z]
    · let a : outside S := ⟨x,mem_sdiff.mpr ⟨mem_univ _,inside⟩⟩
      let z := f a
      have e : ∃ a : outside S,f a=z := ⟨a,rfl⟩
      refine ⟨B z,mem_image_of_mem _ (mem_attach _ _),?_⟩
      dsimp only [B]
      rw [dif_pos e]
      have id : Classical.choose e=a := inj (Classical.choose_spec e)
      rw [id]
      exact mem_insert_of_mem (mem_singleton_self _)
  have clique (T : Finset V) (ht : T∈C) :
      ∀ a∈T,∀ b∈T,a≠b → G.Adj a b := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    intro a ha b hb ne
    unfold B at ha hb
    by_cases e : ∃ x : outside S,f x=z
    · rw [dif_pos e] at ha hb
      have adj := hf (Classical.choose e)
      rw [Classical.choose_spec e] at adj
      rcases mem_insert.mp ha with a1|a2 <;> rcases mem_insert.mp hb with b1|b2
      · exact (ne (a1.trans b1.symm)).elim
      · rw [a1,mem_singleton.mp b2]; exact adj
      · rw [mem_singleton.mp a2,b1]; exact adj.symm
      · exact (ne ((mem_singleton.mp a2).trans (mem_singleton.mp b2).symm)).elim
    · rw [dif_neg e] at ha hb
      exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  exact ⟨C,⟨clique,cover⟩,card_image_le.trans card_attach.le⟩

omit [DecidableRel G.Adj] in
theorem normalized_1132 (acyc : G.IsAcyclic) (some : ∃ S,OuterDominates G S) :
    cliqueNumber G≤outerDomination G := by
  obtain ⟨T,ht⟩ := some
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem (s:={n | ∃ D : Finset V,D.card=n ∧ OuterDominates G D}) ⟨_,T,rfl,ht⟩
  have eq : S.card=outerDomination G := hs
  obtain ⟨C,hC,le⟩ := outer_clique_cover G acyc h
  rw [←eq]
  exact (Nat.sInf_le (s:={n | ∃ M : Finset (Finset V),RainbowClique.CliqueCover G M ∧ M.card=n})
    ⟨C,hC,rfl⟩).trans le

#print axioms outer_injection
#print axioms normalized_1132
end OuterTreeClique
