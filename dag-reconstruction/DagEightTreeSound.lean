import DagEightTreeShapeData

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagArcCount DagKelly
open DagTreeParentEncoding DagEightDense DagJointDegree
open private oriented_of_wf from DagJointDegreeRecover

namespace DagEightTree
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

private theorem parent_congr {p q : Fin 8→Fin 8} (agree : ∀ a≠0,p a=q a) (a b : Fin 8) :
    pAdj p a b ↔ pAdj q a b := by
  by_cases a0 : a=0
  · subst a
    by_cases b0 : b=0
    · subst b; simp [pAdj]
    · simp [pAdj,agree b b0]
  · by_cases b0 : b=0
    · subst b; simp [pAdj,agree a a0]
    · simp [pAdj,agree a a0,agree b b0]

private theorem iso_shadow {G H : Graph 8} {e : Equiv.Perm (Fin 8)}
    (hi : ∀ a b,G a b=H (e a) (e b)) (a b : Fin 8) :
    (weakSimple G).Adj a b ↔ (weakSimple H).Adj (e a) (e b) := by
  change (a≠b ∧ (G a b=true ∨ G b a=true)) ↔
    (e a≠e b ∧ (H (e a) (e b)=true ∨ H (e b) (e a)=true))
  rw [hi a b,hi b a]
  exact and_congr_left' (not_congr e.injective.eq_iff.symm)

private theorem parent_certificate_shape (parents : ∀ k,∃ w,ParentGood k w)
    {G : Graph 8} (wf : WellFounded (fun a b=>G a b=true)) (co : WeakConnected G univ)
    (cnt : arcCount G univ=7) : ∃ i d,Iso G (orientedRep i d) := by
  have lp : Loopless G := fun a=>Bool.eq_false_iff.mpr (wf.irrefl.irrefl a)
  obtain ⟨p,r,early,⟨φ,φeq⟩⟩ := weak_tree_representation lp co cnt
  obtain ⟨k,agree⟩ := parents_coverage p early
  obtain ⟨w,inj,check⟩ := parents k
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective (parentPerm w) (Finite.injective_iff_bijective.mp inj)
  let e := φ.trans σ
  have h (a b : Fin 8) : (weakSimple G).Adj a b ↔
      edgeSetAdj (repEdges (parentType w)) (e a) (e b) :=
    (iso_shadow φeq a b).trans ((weak_treeCode p r early (φ a) (φ b)).trans
      ((parent_congr agree (φ a) (φ b)).symm.trans (check (φ a) (φ b))))
  let H := rename G e.symm
  have he (a b : Fin 8) : G a b=H (e a) (e b) := by simp [H,rename]
  have hh (a b : Fin 8) : (weakSimple H).Adj a b ↔
      edgeSetAdj (repEdges (parentType w)) a b := by
    have e₁ := iso_shadow he (e.symm a) (e.symm b)
    have e₂ := h (e.symm a) (e.symm b)
    simpa only [Equiv.apply_symm_apply] using e₁.symm.trans e₂
  have ori : Oriented H := oriented_of_wf (wf_of_iso wf ⟨e,he⟩)
  obtain ⟨d,hd⟩ := orientation_from_shadow ori (repEdges (parentType w))
    (repEdge_ascending (parentType w)) hh
  exact ⟨parentType w,d,e,fun a b=>by change G a b = orientedCode (repEdges (parentType w)) (fun i=>d.val.testBit i.val) (e a) (e b); rw [←hd]; exact he a b⟩

private theorem canon_of_tree (parents : ∀ k,∃ w,ParentGood k w) (lookup : ℕ→ℕ)
    (orient : ∀ i d,∃ w k g p,LookupValid lookup i d w k g p)
    {G : Graph 8} (wf : WellFounded (fun a b=>G a b=true)) (co : WeakConnected G univ)
    (cnt : arcCount G univ=7) : Iso G (reprCode (lookup (key G))) := by
  obtain ⟨i,d,c⟩ := parent_certificate_shape parents wf co cnt
  have ke := key_eq (DagSeven.sameDeck_of_iso c)
  obtain ⟨w,a,b,c',test⟩ := orient i d
  obtain ⟨v,hv⟩ := lookup_sound test
  obtain ⟨u,hu⟩ := c
  rw [ke]
  exact ⟨u.trans v,fun i j=>(hu i j).trans (hv (u i) (u j))⟩

/-- Exactly seven arcs at order eight are reconstructible once the finite
tree and orientation tables have both been certified. -/
theorem reconstruct_with_data (parents : ∀ k,∃ w,ParentGood k w) (lookup : ℕ→ℕ)
    (orient : ∀ i d,∃ w k g p,LookupValid lookup i d w k g p)
    {G H : Graph 8} (deck : SameDeck G H) (wf : WellFounded (fun a b=>G a b=true))
    (cnt : arcCount G univ=7) : Iso G H := by
  by_cases gc : WeakConnected G univ
  · have hc : WeakConnected H univ := by
      by_contra ng
      exact DagDisconnected.disconnected_deck (by decide : 2≤7) (deck_symm_dag deck) ng gc
    have Hwf := DagRecognize.dag_recognizable (by decide : 3≤7) deck wf
    have hcnt := (arc_reconstruct (by decide : 2≤7) deck).symm.trans cnt
    obtain ⟨g,hg⟩ := canon_of_tree parents lookup orient wf gc cnt
    rw [key_eq deck] at hg
    obtain ⟨f,hf⟩ := canon_of_tree parents lookup orient Hwf hc hcnt
    refine ⟨g.trans f.symm,fun i j=>?_⟩
    rw [hg]
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using
      (hf (f.symm (g i)) (f.symm (g j))).symm
  · exact DagDisconnected.reconstruct (by decide : 2≤7) deck gc

#print axioms reconstruct_with_data
end DagEightTree
