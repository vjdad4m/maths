import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import MatchingTotal

namespace DegreeTwoDomination
open SimpleGraph MatchingTotal Finset

/-- Each consecutive triple takes its middle vertex, with a final singleton
taking itself. The construction only requires the consecutive edges. -/
theorem consecutive_centers {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (f : Fin n ≃ V)
    (adj : ∀ i j : Fin n,i.val+1=j.val ∨ j.val+1=i.val → G.Adj (f i) (f j)) :
    ∃ S : Finset V,Dominates G S ∧ S.card ≤ (n+2)/3 := by
  classical
  have nzero : n=0 → IsEmpty V := fun h =>
    ⟨fun v=>by have k := (f.symm v).isLt; omega⟩
  by_cases z : n=0
  · exact ⟨∅,fun v=>((nzero z).false v).elim,by simp⟩
  let c (i : Fin ((n+2)/3)) : Fin n := ⟨min (3*i.val+1) (n-1),by omega⟩
  let S := (univ : Finset (Fin ((n+2)/3))).image (fun i=> f (c i))
  refine ⟨S,?_,card_image_le.trans (by simp)⟩
  intro v
  let j := f.symm v
  let k : Fin ((n+2)/3) := ⟨j.val/3,by have u := j.isLt; omega⟩
  have cv : f (c k)∈S := mem_image.mpr ⟨k,mem_univ _,rfl⟩
  have near : j=(c k) ∨ j.val+1=(c k).val ∨ (c k).val+1=j.val := by
    have u := j.isLt
    by_cases h : j.val=(c k).val
    · exact .inl (Fin.ext h)
    · apply Or.inr
      dsimp [c,k] at *
      omega
  have eq : f j=v := f.apply_symm_apply v
  rcases near with a|b|b
  · exact .inl (eq ▸ (a.symm ▸ cv))
  · exact .inr ⟨_,cv,eq ▸ adj j (c k) (.inl b)⟩
  · exact .inr ⟨_,cv,eq ▸ adj j (c k) (.inr b)⟩

private theorem internal_full {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    {i : ℕ} (i0 : 0 < i) (il : i < p.length) (cap : G.degree (p.getVert i) ≤ 2)
    {w : V} (e : G.Adj (p.getVert i) w) : w∈p.support := by
  classical
  have F : G.Adj (p.getVert i) (p.getVert (i-1)) := by
    have q := p.adj_getVert_succ (i:=i-1) (by omega)
    rw [show i-1+1=i by omega] at q
    exact q.symm
  have L := p.adj_getVert_succ il
  have ne : p.getVert (i-1)≠p.getVert (i+1) := fun h=>by
    have inj := hp.getVert_injOn (by show i-1 ≤ p.length; omega)
      (by show i+1 ≤ p.length; omega) h
    omega
  let S : Finset V := {p.getVert (i-1),p.getVert (i+1)}
  have sub : S⊆G.neighborFinset (p.getVert i) :=
    insert_subset ((G.mem_neighborFinset _ _).mpr F) (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr L))
  have eq : S=G.neighborFinset (p.getVert i) := by
    apply eq_of_subset_of_card_le sub
    rw [card_neighborFinset_eq_degree]
    have h : S.card=2 := card_pair ne
    omega
  have hh : w∈S := eq.symm ▸ (G.mem_neighborFinset _ _).mpr e
  rcases (show w=p.getVert (i-1) ∨ w=p.getVert (i+1) by simpa [S] using hh) with rfl|rfl
  · exact p.getVert_mem_support _
  · exact p.getVert_mem_support _

private theorem spanning_path {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (co : G.Connected) (cap : ∀ a,G.degree a ≤ 2) :
    ∃ (a b : V) (p : G.Walk a b),p.IsHamiltonian := by
  classical
  let T : Set ℕ := {n | ∃ (a b : V) (p : G.Walk a b),p.IsPath ∧ p.length=n}
  obtain ⟨r⟩ := co.nonempty
  have bd : BddAbove T := by
    refine ⟨Fintype.card V,?_⟩
    rintro n ⟨a,b,p,hp,rfl⟩
    let f (i : Fin (p.length+1)) := p.getVert i.val
    have inj : Function.Injective f := by
      intro i j e
      exact Fin.ext (hp.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e)
    have k := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin] at k
    exact (Nat.le_succ _).trans k
  obtain ⟨a,b,p,hp,sz⟩ := Nat.sSup_mem (s:=T) ⟨0,r,r,.nil,by simp,rfl⟩ bd
  have closed (v w : V) (m : v∈p.support) (e : G.Adj v w) : w∈p.support := by
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem m
    have hc : i ≤ p.length := by rw [p.length_support] at hi; omega
    have vEq : p.getVert i=v := by
      have q := p.getVert_eq_support_getElem? hc
      rw [List.getElem?_eq_getElem hi,he] at q
      exact Option.some.inj q
    by_cases zero : i=0
    · have va : v=a := by simpa [zero] using vEq.symm
      have ea : G.Adj a w := va ▸ e
      by_contra hb
      have top : (Walk.cons ea.symm p).length ≤ sSup T := le_csSup bd
        ⟨w,b,_,hp.cons hb,rfl⟩
      simp only [Walk.length_cons] at top
      omega
    by_cases last : i=p.length
    · have vb : v=b := by simpa [last] using vEq.symm
      have eb : G.Adj b w := vb ▸ e
      by_contra hb
      have top : (p.concat eb).length ≤ sSup T := le_csSup bd
        ⟨a,w,_,hp.concat hb eb,rfl⟩
      rw [Walk.length_concat] at top
      omega
    exact internal_full G p hp (by omega) (by omega) (cap _) (vEq.symm ▸ e)
  have carry {v w : V} (q : G.Walk v w) (m : v∈p.support) : w∈p.support := by
    induction q with
    | nil => exact m
    | cons e _ ih => exact ih (closed _ _ m e)
  refine ⟨a,b,p,hp.isHamiltonian_of_mem (fun v=>?_ )⟩
  obtain ⟨q⟩ := co a v
  exact carry q (Walk.start_mem_support _)

theorem connected_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (co : G.Connected) (cap : ∀ a,G.degree a ≤ 2) :
    ∃ S : Finset V,Dominates G S ∧ S.card ≤ (Fintype.card V+2)/3 := by
  obtain ⟨a,b,p,ham⟩ := spanning_path G co cap
  rw [←ham.length_support]
  refine consecutive_centers G ham.getVertEquiv ?_
  intro i j e
  have il : i.val < p.support.length := i.isLt
  have jl : j.val < p.support.length := j.isLt
  have length_eq := p.length_support
  change G.Adj (p.getVert i.val) (p.getVert j.val)
  rcases e with ij|ji
  · rw [←ij]
    exact p.adj_getVert_succ (by omega)
  · rw [←ji]
    exact (p.adj_getVert_succ (by omega)).symm

#print axioms connected_bound
end DegreeTwoDomination
