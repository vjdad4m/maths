import SteinerCliqueRoot
import TriameterCliqueArms

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} {G : SimpleGraph V}

def PathArm.fromIndex {root : V} {n : ℕ} (A : PathArm G root n) (i : Fin (n+1)) :
    PathArm G (A.vertex i) (n-i.val) where
  vertex := ⟨fun j=>A.vertex ⟨i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩,
    fun j k e=>by
      have q := congrArg Fin.val (A.vertex.injective e)
      apply Fin.ext
      change i.val+j.val=i.val+k.val at q
      omega⟩
  initial := by
    change A.vertex ⟨i.val+0,_⟩ = A.vertex i
    apply congrArg A.vertex
    apply Fin.ext
    simp
  step j k h := by
    apply A.step
    change i.val+j.val+1=i.val+k.val
    omega

theorem PathArm.fromIndex_tip {root : V} {n : ℕ} (A : PathArm G root n) (i : Fin (n+1)) :
    (A.fromIndex i).tip=A.tip := by
  change A.vertex ⟨i.val+(n-i.val),_⟩ = A.vertex (Fin.last n)
  apply congrArg A.vertex
  apply Fin.ext
  change i.val+(n-i.val)=n
  have := i.isLt
  omega

theorem PathArm.fromIndex_tail_witness {root : V} {n : ℕ} (A : PathArm G root n) (i : Fin (n+1))
    {v : V} (h : v∈(A.fromIndex i).tailSet) :
    ∃ j : Fin (n+1), i.val < j.val ∧ A.vertex j=v := by
  obtain ⟨j,hj,e⟩ := h
  refine ⟨⟨i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩,?_,e⟩
  change i.val < i.val+j.val
  omega

variable [DecidableEq V]

def PathArm.cliqueCut {root : V} {n : ℕ} (A : PathArm G root n) (S : Finset V) : Fin (n+1) :=
  if A.first∈S then A.firstIndex else 0

def PathArm.cliquePort {root : V} {n : ℕ} (A : PathArm G root n) (S : Finset V) : V :=
  A.vertex (A.cliqueCut S)

theorem PathArm.cliquePort_mem {root : V} {n : ℕ} (A : PathArm G root n) {S : Finset V}
    (rootS : root∈S) : A.cliquePort S∈S := by
  by_cases e : A.first∈S
  · unfold PathArm.cliquePort PathArm.cliqueCut
    rw [if_pos e]
    exact e
  · unfold PathArm.cliquePort PathArm.cliqueCut
    rwa [if_neg e,A.initial]

theorem PathArm.cliquePort_eq_root_of_cut_zero {root : V} {n : ℕ} (A : PathArm G root n)
    (S : Finset V) (h : (A.cliqueCut S).val=0) : A.cliquePort S=root :=
  (congrArg A.vertex (Fin.ext h)).trans A.initial

theorem PathArm.first_eq_root_of_cut_zero {root : V} {n : ℕ} (A : PathArm G root n)
    {S : Finset V} (h : (A.cliqueCut S).val=0) (mem : A.first∈S) : A.first=root := by
  have q := A.cliquePort_eq_root_of_cut_zero S h
  unfold PathArm.cliquePort PathArm.cliqueCut at q
  rw [if_pos mem] at q
  exact q

theorem PathArm.cliquePort_tail_of_cut_ne_zero {root : V} {n : ℕ} (A : PathArm G root n)
    (S : Finset V) (h : (A.cliqueCut S).val≠0) : A.cliquePort S∈A.tailSet :=
  ⟨_,Nat.pos_of_ne_zero h,rfl⟩

theorem PathArm.cliquePort_ne_of_not_both_zero {root : V} {a b : ℕ}
    (A : PathArm G root a) (B : PathArm G root b) (ab : Disjoint A.tailSet B.tailSet)
    (S : Finset V) (ne : ¬((A.cliqueCut S).val=0 ∧ (B.cliqueCut S).val=0)) :
    A.cliquePort S≠B.cliquePort S := by
  intro e
  by_cases h : (A.cliqueCut S).val=0
  · have t := B.cliquePort_tail_of_cut_ne_zero S (fun q=>ne ⟨h,q⟩)
    rw [←e,A.cliquePort_eq_root_of_cut_zero S h] at t
    exact B.root_not_tail t
  · have t := A.cliquePort_tail_of_cut_ne_zero S h
    by_cases q : (B.cliqueCut S).val=0
    · rw [e,B.cliquePort_eq_root_of_cut_zero S q] at t
      exact A.root_not_tail t
    · exact Set.disjoint_left.mp ab t (by rw [e]; exact B.cliquePort_tail_of_cut_ne_zero S q)

theorem PathArm.afterCut_outside_clique {root : V} {n : ℕ} (A : PathArm G root n)
    (S : Finset V) (shallow : ∀ i,A.vertex i∈S → i.val ≤ 1) :
    ∀ v∈(A.fromIndex (A.cliqueCut S)).tailSet,v∉S := by
  intro v hv sv
  obtain ⟨j,hj,jv⟩ := A.fromIndex_tail_witness _ hv
  have bound := shallow j (by rwa [jv])
  have j1 : j.val=1 := by omega
  have eq : j=A.firstIndex := Fin.ext (by
    change j.val=min n 1
    have := j.isLt
    omega)
  have fS : A.first∈S := by
    unfold PathArm.first
    rwa [←eq,jv]
  rw [PathArm.cliqueCut,if_pos fS,←eq] at hj
  exact (not_lt_of_ge le_rfl) hj

variable [Fintype V] [DecidableRel G.Adj]

theorem SteinerArms.minimum_clique_ports_bound {x y z : V}
    (D : SteinerArms G x y z) (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {S : Finset V} (cl : G.IsClique (S:Set V)) (sz : S.card=4) (many : 2 < (D.cliqueMeet S).card)
    {M : Family V} (m : IsMaximum G M) :
    G.dist x y+G.dist x z+G.dist y z+3≤4*M.card := by
  classical
  have rootS := D.minimum_cliqueMeet_root_mem minimum cl many
  have incl := D.minimum_cliqueMeet_subset_firsts minimum cl many
  have small {u v w : V} (sub : D.cliqueMeet S ⊆ {D.root,u,v,w})
      (eu : u∈S→u=D.root) (ev : v∈S→v=D.root) : False := by
    have shrink : D.cliqueMeet S⊆{D.root,w} := by
      intro q hq
      have p := sub hq
      have qS := ((D.mem_cliqueMeet S q).mp hq).1
      simp only [mem_insert,mem_singleton] at p ⊢
      rcases p with e|e|e|e
      · exact Or.inl e
      · exact Or.inl (e.trans (eu (e ▸ qS)))
      · exact Or.inl (e.trans (ev (e ▸ qS)))
      · exact Or.inr e
    have upper := card_le_card shrink
    have two := card_insert_le (s:={w}) (a:=D.root)
    rw [card_singleton] at two
    omega
  have ab : ¬((D.A.cliqueCut S).val=0 ∧ (D.B.cliqueCut S).val=0) := fun h =>
    small incl (D.A.first_eq_root_of_cut_zero h.1) (D.B.first_eq_root_of_cut_zero h.2)
  have ac : ¬((D.A.cliqueCut S).val=0 ∧ (D.C.cliqueCut S).val=0) := fun h => by
    have sub : D.cliqueMeet S ⊆ {D.root,D.A.first,D.C.first,D.B.first} := by
      intro q qh
      have hi := incl qh
      simp only [mem_insert,mem_singleton] at hi ⊢
      tauto
    exact small sub (D.A.first_eq_root_of_cut_zero h.1) (D.C.first_eq_root_of_cut_zero h.2)
  have bc : ¬((D.B.cliqueCut S).val=0 ∧ (D.C.cliqueCut S).val=0) := fun h => by
    have sub : D.cliqueMeet S ⊆ {D.root,D.B.first,D.C.first,D.A.first} := by
      intro q qh
      have hi := incl qh
      simp only [mem_insert,mem_singleton] at hi ⊢
      tauto
    exact small sub (D.B.first_eq_root_of_cut_zero h.1) (D.C.first_eq_root_of_cut_zero h.2)
  have inclTail {root : V} {n : ℕ} (A : PathArm G root n) (i : Fin (n+1)) :
      (A.fromIndex i).tailSet⊆A.tailSet := by
    intro w h
    obtain ⟨j,ij,e⟩ := A.fromIndex_tail_witness i h
    exact ⟨j,by omega,e⟩
  obtain ⟨sa,sb,sc⟩ := D.minimum_cliqueMeet_shallow minimum cl many
  let A := D.A.fromIndex (D.A.cliqueCut S)
  let B := D.B.fromIndex (D.B.cliqueCut S)
  let C := D.C.fromIndex (D.C.cliqueCut S)
  have bound : G.dist A.tip B.tip+G.dist A.tip C.tip+G.dist B.tip C.tip+3≤4*M.card :=
    tips_distance_four_matching_of_clique_ports G m cl sz
    (D.A.cliquePort_mem rootS) (D.B.cliquePort_mem rootS) (D.C.cliquePort_mem rootS)
    (D.A.cliquePort_ne_of_not_both_zero D.B D.ab S ab)
    (D.A.cliquePort_ne_of_not_both_zero D.C D.ac S ac)
    (D.B.cliquePort_ne_of_not_both_zero D.C D.bc S bc)
    A B C
    (Set.disjoint_left.mpr fun _ h q=>Set.disjoint_left.mp D.ab (inclTail _ _ h) (inclTail _ _ q))
    (Set.disjoint_left.mpr fun _ h q=>Set.disjoint_left.mp D.ac (inclTail _ _ h) (inclTail _ _ q))
    (Set.disjoint_left.mpr fun _ h q=>Set.disjoint_left.mp D.bc (inclTail _ _ h) (inclTail _ _ q))
    (D.A.afterCut_outside_clique S sa) (D.B.afterCut_outside_clique S sb) (D.C.afterCut_outside_clique S sc)
  have ea : A.tip=x := (D.A.fromIndex_tip _).trans D.x_eq
  have eb : B.tip=y := (D.B.fromIndex_tip _).trans D.y_eq
  have ec : C.tip=z := (D.C.fromIndex_tip _).trans D.z_eq
  simpa only [ea,eb,ec] using bound

#print axioms SteinerArms.minimum_clique_ports_bound
end MaximumMatchingAugment
