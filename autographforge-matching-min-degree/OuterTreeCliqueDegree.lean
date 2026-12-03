import OuterTreeIndependence
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace OuterTreeCliqueDegree
open SimpleGraph MatchingTotal Finset
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open private chooseMin attach_unique from OuterTreeSize
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem clique_cover_bound {D : Finset V} (tr : G.IsTree) (ok : OuterConnected G D) :
    Gᶜ.Colorable D.card := by
  classical
  have act (v : V) (out : v∉D) : ∃ d : D,G.Adj d.val v := by
    obtain ⟨b,h,e⟩ := (ok.1 v).resolve_left out
    exact ⟨⟨b,h⟩,e.symm⟩
  let c (v : V) : D := if h : v∈D then ⟨v,h⟩ else (act v h).choose
  let f := Fintype.equivFin D
  have col (u v : V) (e : Gᶜ.Adj u v) : c u≠c v := by
    intro eq
    have r := congrArg Subtype.val eq
    have ⟨ne,no⟩ := e
    by_cases U : u∈D <;> by_cases W : v∈D
    · exact ne (by simpa [c,U,W] using r)
    · have h : u=(act v W).choose.val := by simpa [c,U,W] using r
      exact no (h.symm ▸ (act v W).choose_spec)
    · have h : (act u U).choose.val=v := by simpa [c,U,W] using r
      exact no (h ▸ (act u U).choose_spec.symm)
    · have h : (act u U).choose.val=(act v W).choose.val := by simpa [c,U,W] using r
      have vu : G.Adj (act u U).choose.val v := h.symm ▸ (act v W).choose_spec
      exact ne (attach_unique G tr ok.2 U W (act u U).choose.prop (act u U).choose_spec vu).symm
  have sz := Fintype.card_coe D
  rw [←sz]
  exact ⟨Coloring.mk (f ∘ c) (fun h ne=>col _ _ h (f.injective ne))⟩

noncomputable def cliqueCover :=
  sInf {n : ℕ | Gᶜ.Colorable n}

theorem row5385 (valid : ∃ D,OuterConnected G D)
    (h : outerNumber G<cliqueCover G) : ¬G.IsTree := by
  intro t
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have b : cliqueCover G≤D.card :=
    Nat.sInf_le (s:={n : ℕ | Gᶜ.Colorable n}) (clique_cover_bound G t ok)
  omega

variable [DecidableRel G.Adj]

theorem maximum_degree_bound {D : Finset V} (tr : G.IsTree) (ok : OuterConnected G D) (a : V) :
    G.degree a≤D.card := by
  classical
  let N := G.neighborFinset a
  have e (x : N) : G.Adj a x.val := (G.mem_neighborFinset _ _).mp x.prop
  have assign (x : N) (out : x.val∉D) : ∃ d : D,G.Adj d.val x.val := by
    obtain ⟨d,h,p⟩ := (ok.1 x.val).resolve_left out
    exact ⟨⟨d,h⟩,p.symm⟩
  let f (x : N) : D := if h : x.val∈D then ⟨x.val,h⟩ else if q : a∈D then ⟨a,q⟩ else (assign x h).choose
  have img (x : N) (h : x.val∉D) : G.Adj (f x).val x.val := by
    by_cases q : a∈D
    · simpa [f,h,q] using e x
    · simpa [f,h,q] using (assign x h).choose_spec
  have cross (x y : N) (hx : x.val∈D) (hy : y.val∉D) (q : f x=f y) : False := by
    have fx : (f x).val=x.val := by simp [f,hx]
    have fy : (f y).val=x.val := (congrArg Subtype.val q).symm.trans fx
    by_cases h : a∈D
    · have equal : a=x.val := by simpa [f,hy,h] using fy
      exact (e x).ne equal
    · have xY : G.Adj x.val y.val := fy ▸ img y hy
      exact (e y).ne (attach_unique G tr ok.2 h hy hx (e x).symm xY).symm
  have inj : Function.Injective f := by
    intro x y q
    apply Subtype.ext
    by_cases hx : x.val∈D <;> by_cases hy : y.val∈D
    · simpa [f,hx,hy] using congrArg Subtype.val q
    · exact (cross x y hx hy q).elim
    · exact (cross y x hy hx q.symm).elim
    · have ed : G.Adj (f x).val y.val := q.symm ▸ img y hy
      exact (attach_unique G tr ok.2 hx hy (f x).prop (img x hx) ed).symm
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at bound
  rw [←card_neighborFinset_eq_degree]
  exact bound

theorem row5365 (valid : ∃ D,OuterConnected G D)
    (h : outerNumber G<G.maxDegree) : ¬G.IsTree := by
  intro t
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have b := G.maxDegree_le_of_forall_degree_le D.card (maximum_degree_bound G t ok)
  omega

#print axioms row5385
#print axioms row5365
end OuterTreeCliqueDegree
