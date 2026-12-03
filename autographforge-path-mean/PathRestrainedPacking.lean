import ExactPathMean

open Finset
open scoped BigOperators

namespace PathRestrainedPacking
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

def Step (a b : ℕ) : Prop := a+1=b ∨ b+1=a

def ValidOutside (n : ℕ) (O : Finset ℕ) : Prop :=
  (∀ i∈O,i<n) ∧
  ∀ i∈O,(∃ j∈O,Step i j) ∧ ∃ j<n,j∉O ∧ Step i j

def starts (O : Finset ℕ) : Finset ℕ := O.filter (fun i=>i+1∈O)
def pair (i : ℕ) : Finset ℕ := {i,i+1}
def block (i : ℕ) : Finset ℕ := {i,i+1,i+2}

theorem starts_mem {O : Finset ℕ} {i : ℕ} :
    i∈starts O ↔ i∈O ∧ i+1∈O := mem_filter

theorem first_selected {O : Finset ℕ} {n : ℕ} (h : ValidOutside n O) : 0∉O := by
  intro z
  obtain ⟨⟨a,ao,as⟩,b,_,bo,bs⟩ := h.2 0 z
  unfold Step at as bs
  have e : a=b := by omega
  exact bo (e ▸ ao)

theorem last_selected {O : Finset ℕ} {n : ℕ} (h : ValidOutside n O) : n-1∉O := by
  intro z
  obtain ⟨⟨a,ao,as⟩,b,bl,bo,bs⟩ := h.2 _ z
  have al := h.1 a ao
  unfold Step at as bs
  have e : a=b := by omega
  exact bo (e ▸ ao)

theorem no_three_out {O : Finset ℕ} {n i : ℕ} (h : ValidOutside n O)
    (hi : i∈O) (hj : i+1∈O) : i+2∉O := by
  intro hk
  obtain ⟨a,_,ao,as⟩ := (h.2 _ hj).2
  unfold Step at as
  have e : a=i ∨ a=i+2 := by omega
  exact e.elim (fun eq=>ao (eq.symm ▸ hi)) (fun eq=>ao (eq.symm ▸ hk))

theorem spacing {O : Finset ℕ} {n : ℕ} (h : ValidOutside n O)
    {i j : ℕ} (hi : i∈starts O) (hj : j∈starts O) (lt : i<j) : i+3≤j := by
  obtain ⟨i0,i1⟩ := starts_mem.mp hi
  obtain ⟨j0,j1⟩ := starts_mem.mp hj
  have z := no_three_out h i0 i1
  by_contra b
  have q : j=i+1 ∨ j=i+2 := by omega
  exact q.elim (fun eq=>z (show i+2∈O from by simpa [eq,Nat.add_assoc] using j1))
    (fun eq=>z (eq ▸ j0))

theorem spaced_blocks {O : Finset ℕ} {n : ℕ} (h : ValidOutside n O) :
    (↑(starts O) : Set ℕ).PairwiseDisjoint block := by
  intro i hi j hj ne
  change i∈starts O at hi
  change j∈starts O at hj
  have far := lt_or_gt_of_ne ne
  apply Finset.disjoint_left.mpr
  intro a ai aj
  simp only [block,mem_insert,mem_singleton] at ai aj
  rcases far with lt|gt
  · have q := spacing h hi hj lt
    omega
  · have q := spacing h hj hi gt
    omega

theorem spaced_pairs {O : Finset ℕ} {n : ℕ} (h : ValidOutside n O) :
    (↑(starts O) : Set ℕ).PairwiseDisjoint pair := by
  intro i hi j hj ne
  have sub (a : ℕ) : pair a⊆block a := by simp [pair,block,insert_subset_iff]
  exact Disjoint.mono (sub i) (sub j) (spaced_blocks h hi hj ne)

theorem out_eq_pairs {O : Finset ℕ} {n : ℕ} (h : ValidOutside n O) :
    O=(starts O).biUnion pair := by
  ext i
  rw [mem_biUnion]
  constructor
  · intro hi
    obtain ⟨j,jo,st⟩ := (h.2 i hi).1
    rcases st with e|e
    · exact ⟨i,starts_mem.mpr ⟨hi,e.symm ▸ jo⟩,by simp [pair]⟩
    · exact ⟨j,starts_mem.mpr ⟨jo,e.symm ▸ hi⟩,by simp [pair,e]⟩
  · rintro ⟨j,hj,p⟩
    obtain ⟨j0,j1⟩ := starts_mem.mp hj
    simp only [pair,mem_insert,mem_singleton] at p
    exact p.elim (fun e=>e.symm ▸ j0) (fun e=>e.symm ▸ j1)

theorem pair_card (i : ℕ) : (pair i).card=2 := by
  have ne : i≠i+1 := by omega
  simp [pair,ne]

theorem block_card (i : ℕ) : (block i).card=3 := by
  have ne1 : i≠i+1 := by omega
  have ne2 : i≠i+2 := by omega
  have ne3 : i+1≠i+2 := by omega
  simp [block,ne1,ne2,ne3]

theorem packing {O : Finset ℕ} {n : ℕ} (h : ValidOutside n O) :
    O.card=2*(starts O).card ∧ 3*(starts O).card≤n-1 := by
  constructor
  · rw [out_eq_pairs h,card_biUnion (spaced_pairs h)]
    -- Retain the original start set on the right after the rewrite.
    simp [pair_card,Nat.mul_comm,←out_eq_pairs h]
  · have sub : (starts O).biUnion block⊆(range n).erase 0 := by
      intro a ha
      obtain ⟨i,hi,ai⟩ := mem_biUnion.mp ha
      obtain ⟨i0,i1⟩ := starts_mem.mp hi
      have nz : i≠0 := fun e=>first_selected h (e ▸ i0)
      have il := h.1 _ i1
      have ni : i+1≠n-1 := fun e=>last_selected h (e ▸ i1)
      simp only [block,mem_insert,mem_singleton] at ai
      apply mem_erase.mpr
      exact ⟨by omega,mem_range.mpr (by omega)⟩
    have bound := card_le_card sub
    rw [card_biUnion (spaced_blocks h)] at bound
    have eq : ((range n).erase 0).card=n-1 := by
      by_cases e : n=0
      · simp [e]
      · rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range]
    simp only [block_card,sum_const,nsmul_eq_mul,eq] at bound
    simpa [Nat.mul_comm] using bound

#print axioms packing
end PathRestrainedPacking
