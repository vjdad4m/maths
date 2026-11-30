import CardinalityDominatedTriple

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Any triple in a negative-score family has a witness containing one
specified point of the triple and neither of the other two. -/
theorem negative_scores_triple_singleton_trace
    (F : Finset (Finset V)) (x y z : V) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (top : ({x,y,z}:Finset V)∈F) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hx : score F x<0) (hy : score F y<0) :
    ∃ A∈F, A∩{x,y,z}={z} := by
  classical
  by_contra! no
  have guard (A : Finset V) (aF : A∈F) (az : z∈A) : x∈A ∨ y∈A := by
    by_contra! b
    apply no A aF
    ext v
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨av,rfl|rfl|rfl⟩
      · exact (b.1 av).elim
      · exact (b.2 av).elim
      · rfl
    · rintro rfl
      exact ⟨az,Or.inr (Or.inr rfl)⟩
  have good := score_pair_of_dominated_triple F x y z xy xz yz top hu guard
  omega

/-- Every nonempty subset of a three-element member occurs as a trace
whenever all three points in that member have negative scores.
Consequently a counterexample must realize all seven nonempty traces
on every triple it contains. -/
theorem negative_scores_triple_realizes_nonempty_traces
    (F : Finset (Finset V)) (T : Finset V) (top : T∈F) (t3 : T.card=3)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (bad : ∀ x∈T,score F x<0) :
    ∀ B⊆T, B.Nonempty → ∃ A∈F,A∩T=B := by
  classical
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp t3
  let K : Finset V := {x,y,z}
  let P := F.image (fun A => A∩K)
  have hx := bad x (by simp)
  have hy := bad y (by simp)
  have hz := bad z (by simp)
  have zy : ({y,z,x}:Finset V) = K := by
    ext v
    simp only [K,mem_insert,mem_singleton]
    tauto
  have zx : ({x,z,y}:Finset V) = K := by
    ext v
    simp only [K,mem_insert,mem_singleton]
    tauto
  have one (v : V) (vK : v∈K) : ({v}:Finset V)∈P := by
    simp only [K,mem_insert,mem_singleton] at vK
    rcases vK with e|e|e
    · subst v
      obtain ⟨A,a,eq⟩ := negative_scores_triple_singleton_trace F y z x yz xy.symm xz.symm
        (zy.symm ▸ top) hu hy hz
      exact mem_image.mpr ⟨A,a,by rwa [zy] at eq⟩
    · subst v
      obtain ⟨A,a,eq⟩ := negative_scores_triple_singleton_trace F x z y xz xy yz.symm
        (zx.symm ▸ top) hu hx hz
      exact mem_image.mpr ⟨A,a,by rwa [zx] at eq⟩
    · subst v
      obtain ⟨A,a,eq⟩ := negative_scores_triple_singleton_trace F x y z xy xz yz top hu hx hy
      exact mem_image.mpr ⟨A,a,eq⟩
  have unionP (A B : Finset V) (a : A∈P) (b : B∈P) : A∪B∈P := by
    obtain ⟨I,iF,rfl⟩ := mem_image.mp a
    obtain ⟨J,jF,rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨I∪J,hu I iF J jF,by
      ext v
      simp only [mem_inter,mem_union]
      tauto⟩
  have all (B : Finset V) (sub : B⊆K) (ne : B.Nonempty) : B∈P := by
    induction B using Finset.induction_on with
    | empty => simp at ne
    | insert v B _ ih =>
      have vK : v∈K := sub (mem_insert_self ..)
      have small : B⊆K := (subset_insert _ _).trans sub
      by_cases b : B.Nonempty
      · have u := unionP {v} B (one v vK) (ih small b)
        simpa only [singleton_union] using u
      · rw [not_nonempty_iff_eq_empty.mp b]
        exact one v vK
  intro B sub ne
  exact mem_image.mp (all B sub ne)

#print axioms negative_scores_triple_singleton_trace
#print axioms negative_scores_triple_realizes_nonempty_traces
end UnionClosedBoundary
