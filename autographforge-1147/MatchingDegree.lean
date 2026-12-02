import MatchingTotal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Any maximal matching of a nonempty triangle-free graph has size
at least its minimum degree. A local statement also holds at every
unmatched vertex whose neighborhood is independent. -/
namespace MatchingDegree
open Finset SimpleGraph MatchingTotal
open scoped Sym2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem edge_iff (e : Finset V) : e∈edges G ↔ ∃ x y,G.Adj x y ∧ e={x,y} := by
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ x y => exact ⟨x,y,G.mem_edgeFinset.mp hp,Sym2.toFinset_mk_eq⟩
  · rintro ⟨x,y,ha,rfl⟩
    exact mem_image.mpr ⟨s(x,y),G.mem_edgeFinset.mpr ha,Sym2.toFinset_mk_eq⟩

private theorem edge_card {e : Finset V} (he : e∈edges G) : e.card=2 := by
  obtain ⟨x,y,e,rfl⟩ := (edge_iff G _).mp he
  exact card_pair e.ne

theorem unmatched_degree_bound {M : Family V} (hM : MaxMatching (edges G) M)
    {v : V} (hU : v∉M.biUnion id)
    (indep : ∀ a b, G.Adj v a → G.Adj v b → ¬G.Adj a b) :
    G.degree v ≤ M.card := by
  classical
  have choose_edge (w : G.neighborFinset v) : ∃ p∈M,w.val∈p := by
    have e : G.Adj v w.val := (G.mem_neighborFinset v _).mp w.property
    obtain ⟨p,hp,hmeet⟩ := hM.2.2 {v,w.val} ((edge_iff G _).mpr ⟨v,w.val,e,rfl⟩)
    obtain ⟨z,hz,hzp⟩ := Finset.not_disjoint_iff.mp hmeet
    rcases (show z=v ∨ z=w.val from by simpa using hz) with rfl|rfl
    · exact (hU (mem_biUnion.mpr ⟨p,hp,hzp⟩)).elim
    · exact ⟨p,hp,hzp⟩
  choose p hp hwp using choose_edge
  let f (w : G.neighborFinset v) : M := ⟨p w,hp w⟩
  have inj : Function.Injective f := by
    intro a b e
    by_contra hb
    have hab : a.val≠b.val := fun H=>hb (Subtype.ext H)
    have H : p a = p b := congrArg Subtype.val e
    obtain ⟨x,y,hxy,he⟩ := (edge_iff G (p a)).mp (hM.1 (hp a))
    have ea := hwp a
    have eb := H.symm ▸ hwp b
    rw [he] at ea eb
    simp only [mem_insert,mem_singleton] at ea eb
    have ab : G.Adj a.val b.val := by
      rcases ea with ea|ea <;> rcases eb with eb|eb
      · exact (hab (ea.trans eb.symm)).elim
      · rw [ea,eb]; exact hxy
      · rw [ea,eb]; exact hxy.symm
      · exact (hab (ea.trans eb.symm)).elim
    exact indep _ _ ((G.mem_neighborFinset v _).mp a.property)
      ((G.mem_neighborFinset v _).mp b.property) ab
  have hc := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_coe,card_neighborFinset_eq_degree] using hc

theorem trianglefree_min_degree_matching [Nonempty V] {M : Family V}
    (hM : MaxMatching (edges G) M)
    (tf : ∀ u v w, G.Adj u v → G.Adj u w → ¬G.Adj v w) :
    ∃ v, G.degree v ≤ M.card := by
  classical
  let C := M.biUnion id
  by_cases hu : C=univ
  · have hC : C.card=2*M.card := by
      change (M.biUnion id).card=_
      rw [card_biUnion]
      · calc
          _ = ∑ _e ∈ M, 2 := sum_congr rfl fun e he => edge_card G (hM.1 he)
          _ = _ := by simp [Nat.mul_comm]
      · intro x hx y hy hxy
        exact hM.2.1 x hx y hy hxy
    rw [hu,card_univ] at hC
    have Mne : M.Nonempty := by
      apply card_pos.mp
      have := Fintype.card_pos (α:=V)
      omega
    obtain ⟨e,he⟩ := Mne
    obtain ⟨a,b,ab,_⟩ := (edge_iff G _).mp (hM.1 he)
    have disj : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
      rw [Finset.disjoint_left]
      intro x ha hb
      exact tf a b x ab ((G.mem_neighborFinset a x).mp ha) ((G.mem_neighborFinset b x).mp hb)
    have Q := card_le_univ (G.neighborFinset a ∪ G.neighborFinset b)
    rw [card_union_of_disjoint disj,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at Q
    by_cases h : G.degree a ≤ M.card
    · exact ⟨a,h⟩
    · exact ⟨b,by omega⟩
  · have ex : ∃ v : V,v∉C := by
      by_contra h
      push Not at h
      exact hu (eq_univ_iff_forall.mpr h)
    obtain ⟨v,hv⟩ := ex
    exact ⟨v,unmatched_degree_bound G hM hv (tf v)⟩

theorem normalized_1147 [Nonempty V] {M : Family V}
    (hM : MaxMatching (edges G) M)
    (bip : ∃ color : V→Bool,∀ u v,G.Adj u v → color u ≠ color v)
    {d : ℕ} (reg : ∀ v,G.degree v=d) : d≤M.card := by
  obtain ⟨col,hc⟩ := bip
  have tf (u v w : V) (a : G.Adj u v) (b : G.Adj u w) : ¬ G.Adj v w := by
    intro e
    have x := hc _ _ a
    have y := hc _ _ b
    have z := hc _ _ e
    cases A : col u <;> cases B : col v <;> cases C : col w <;> simp_all
  obtain ⟨v,hv⟩ := trianglefree_min_degree_matching G hM tf
  exact reg v ▸ hv

#print axioms trianglefree_min_degree_matching
#print axioms normalized_1147
end MatchingDegree
