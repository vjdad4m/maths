import DagJointDegree

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagJointDegree
open private inout_disjoint partition_inside from DagJointDegree

namespace DagJointDegreeRecover
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def shadow (G : Graph n) : Graph n := fun a b=>G a b || G b a

def NoUniversal (G : Graph (n+1)) : Prop :=
  ∀ v,indeg G univ v+outdeg G v<n

private theorem sum_eq_shadow {G : Graph n} (o : Oriented G) (v : Fin n) :
    indeg G univ v+outdeg G v=indeg (shadow G) univ v := by
  have e : In G v ∪ Out G v=In (shadow G) v := by
    ext w
    simp only [Out,In,mem_union,mem_filter,mem_univ,true_and]
    change (w ≠ v ∧ G w v=true) ∨ (w ≠ v ∧ G v w=true) ↔
      w ≠ v ∧ (G w v || G v w)=true
    rw [Bool.or_eq_true]
    tauto
  have z := card_union_of_disjoint (inout_disjoint o v)
  rw [e] at z
  exact z.symm

private theorem shadow_deck {G H : Graph (n+1)} (d : SameDeck G H) :
    SameDeck (shadow G) (shadow H) := by
  obtain ⟨π,e⟩ := d
  refine ⟨π,fun p=>?_⟩
  obtain ⟨σ,h⟩ := e p
  refine ⟨σ,fun a b=>?_⟩
  unfold DagPathSquare.card shadow
  have g (x y : Fin n) : G (p.succAbove x) (p.succAbove y)=
      H ((π p).succAbove (σ x)) ((π p).succAbove (σ y)) := h x y
  rw [g a b,g b a]

theorem transfer_without_universal {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (go : Oriented G) (ho : Oriented H)
    (no : NoUniversal G) : NoUniversal H := by
  intro v
  rw [sum_eq_shadow ho]
  by_contra! fail
  have cap : indeg (shadow H) univ v≤n := indeg_le (shadow H) v
  have eq : indeg (shadow H) univ v=n := by omega
  have enough : 0<profile (shadow H) univ n :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  rw [←reconstruct_indeg_profile hn (shadow_deck deck)] at enough
  obtain ⟨u,um⟩ := card_pos.mp enough
  have h := (mem_filter.mp um).2
  have z := no u
  rw [sum_eq_shadow go,h] at z
  omega

private theorem zero_at_boundary {G : Graph (n+1)} (no : NoUniversal G)
    {i j : ℕ} (bound : n≤i+j) : joint G univ i j=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v vm
  have q := (mem_filter.mp vm).2
  change indeg G univ v=i ∧ outdeg G v=j at q
  have h := no v
  omega

theorem joint_reconstruction {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (go : Oriented G) (ho : Oriented H)
    (no : NoUniversal G) : ∀ i j,joint G univ i j=joint H univ i j := by
  have nh := transfer_without_universal hn deck go ho no
  have descend (k : ℕ) : ∀ i j,n-(i+j)=k → joint G univ i j=joint H univ i j := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i j eq
      by_cases z : n≤i+j
      · rw [zero_at_boundary no z,zero_at_boundary nh z]
      · have h := card_sum_joint deck i j
        rw [recurrence go,recurrence ho] at h
        have e1 : n-((i+1)+j)<k := by omega
        have e2 : n-(i+(j+1))<k := by omega
        rw [ih _ e1 _ _ rfl,ih _ e2 _ _ rfl] at h
        have prod : (n-(i+j))*joint G univ i j=(n-(i+j))*joint H univ i j := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0<n-(i+j)) prod
  exact fun i j=>descend _ i j rfl

private theorem oriented_of_wf {G : Graph n}
    (wf : WellFounded (fun a b=>G a b=true)) : Oriented G := by
  obtain ⟨σ,h⟩ := topological_numbering G wf
  intro a b e f
  have e' : (rename G σ) (σ.symm a) (σ.symm b)=true := by simpa [rename] using e
  have f' : (rename G σ) (σ.symm b) (σ.symm a)=true := by simpa [rename] using f
  exact (lt_asymm (h _ _ e')) (h _ _ f')

theorem joint_reconstruct_dag {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (wf : WellFounded (fun a b=>G a b=true))
    (no : NoUniversal G) : ∀ i j,joint G univ i j=joint H univ i j :=
  joint_reconstruction hn deck (oriented_of_wf wf)
    (oriented_of_wf (DagRecognize.dag_recognizable (by omega) deck wf)) no

#print axioms joint_reconstruction
#print axioms joint_reconstruct_dag
end DagJointDegreeRecover
