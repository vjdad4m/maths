import DoubleRomanCharge
import PathOuterDoubleRoman
import PathAnnihilationExact

open Finset SimpleGraph DoubleRomanCharge
open RomanDiameter (DoubleRoman)
open private neighbors_cap from ExactPathTotal
open private first_degree last_degree from PathAnnihilationExact
open scoped BigOperators

namespace DoubleRomanPathRigidity
set_option maxHeartbeats 3700000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

def atIndex {n : ℕ} (f : Fin n→ℕ) (i : ℕ) : ℕ := if h : i<n then f ⟨i,h⟩ else 0

theorem at_valid {n : ℕ} (f : Fin n→ℕ) {i : ℕ} (h : i<n) :
    atIndex f i=f ⟨i,h⟩ := dif_pos h

private theorem interior_neighbors {n i : ℕ} (p : 0 < i) (q : i + 1 < n) :
    (pathGraph n).neighborFinset ⟨i,by omega⟩=
      {⟨i-1,by omega⟩,⟨i+1,q⟩} := by
  ext v
  rw [mem_neighborFinset,pathGraph_adj,mem_insert,mem_singleton]
  constructor
  · intro e
    have r : i+1=v.val ∨ v.val+1=i := e
    rcases r with e|e
    · exact Or.inr (Fin.ext e.symm)
    · exact Or.inl (Fin.ext (by change v.val=i-1; omega))
  · intro e
    rcases e with e|e
    · exact Or.inr (by rw [e]; change i-1+1=i; omega)
    · exact Or.inl (by rw [e])

private theorem interior_receipt {n i : ℕ} (f : Fin n→ℕ) (p : 0 < i) (q : i + 1 < n) :
    received (pathGraph n) f ⟨i,by omega⟩=
      own (atIndex f i)+gift (atIndex f (i-1))+gift (atIndex f (i+1)) := by
  unfold received
  rw [interior_neighbors p q,sum_pair]
  · rw [at_valid f (by omega : i<n),at_valid f (by omega : i-1<n),at_valid f q]
    omega
  · intro e
    have r := congrArg Fin.val e
    change i-1=i+1 at r
    omega

private theorem first_neighbor {n : ℕ} (h : 2≤n) (v : Fin n)
    (a : (pathGraph n).Adj v ⟨0,by omega⟩) : v=⟨1,by omega⟩ := by
  rw [pathGraph_adj] at a
  change v.val+1=0 ∨ 0+1=v.val at a
  apply Fin.ext
  change v.val=1
  omega

private theorem last_neighbor {n : ℕ} (h : 2≤n) (v : Fin n)
    (a : (pathGraph n).Adj v ⟨n-1,by omega⟩) : v=⟨n-2,by omega⟩ := by
  rw [pathGraph_adj] at a
  change v.val+1=n-1 ∨ n-1+1=v.val at a
  have z := v.isLt
  apply Fin.ext
  change v.val=n-2
  omega

private theorem gift_iff_three (x : ℕ) : gift x=2 ↔ x=3 := by
  by_cases h : x=3
  · simp [gift,h]
  · by_cases e : x=2 <;> simp [gift,h,e]

theorem equality_pattern {n : ℕ} (hn : 2≤n) {f : Fin n→ℕ}
    (dr : DoubleRoman (pathGraph n) f) (h : (∑ v,f v)=n) :
    n%3=0 ∧ ∀ i : Fin n,f i=if i.val%3=1 then 3 else 0 := by
  let G := pathGraph n
  have same := equality_forces G neighbors_cap dr (by simpa using h)
  have stepzero {u v : Fin n} (adj : G.Adj u v) (hu : 2≤f u) : f v=0 :=
    equality_no_adjacent_positive G dr same.1 adj hu
  have noone (v : Fin n) : f v≠1 := equality_no_ones G dr same.1 v
  have endzero {v : Fin n} (deg : G.degree v=1) : f v=0 := by
    have i := noone v
    by_contra z
    have vv := equality_degree_two G dr same.2 (v:=v) (by omega)
    omega
  let left : Fin n := ⟨0,by omega⟩
  let right : Fin n := ⟨n-1,by omega⟩
  have lz : f left=0 := endzero (first_degree G Iso.refl hn)
  have rz : f right=0 := endzero (last_degree G Iso.refl hn)
  have second : atIndex f 1=3 := by
    rcases dr.2.1 left lz with ⟨v,adj,h⟩|⟨a,b,ab,va,vb,_,_⟩
    · rw [at_valid f (by omega : 1<n),←first_neighbor hn v adj]
      exact h
    · exact False.elim (ab ((first_neighbor hn a va).trans (first_neighbor hn b vb).symm))
  have pattern (i : ℕ) (hi : i<n) : atIndex f i=if i%3=1 then 3 else 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases z : i=0
      · subst i
        rw [at_valid f hi]
        exact lz
      by_cases o : i=1
      · subst i
        exact second
      have prev : i-1<n := by omega
      have prev2 : i-2<n := by omega
      have q := ih (i-1) (by omega) prev
      have r := ih (i-2) (by omega) prev2
      have mod3 : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
      have spec := interior_receipt f (i:=i-1) (by omega) (by omega)
      rw [same.1,show i-1-1=i-2 by omega,show i-1+1=i by omega] at spec
      rcases mod3 with e|e|e
      · have h1 : (i-1)%3≠1 := by omega
        have h2 : (i-2)%3=1 := by omega
        simp [h1,h2] at q r
        rw [q,r,show own 0=0 by rfl,show gift 3=2 by rfl,zero_add] at spec
        rw [if_neg (by omega)]
        have vb := noone (⟨i,hi⟩ : Fin n)
        have vc := dr.1 (⟨i,hi⟩ : Fin n)
        have g : gift (atIndex f i)=0 := by omega
        rw [at_valid f hi] at g ⊢
        by_cases a : f (⟨i,hi⟩ : Fin n)=3 <;> by_cases b : f (⟨i,hi⟩ : Fin n)=2 <;>
          simp [gift,a,b] at g <;> omega
      · have h1 : (i-1)%3≠1 := by omega
        have h2 : (i-2)%3≠1 := by omega
        simp [h1,h2] at q r
        rw [q,r,show own 0=0 by rfl,show gift 0=0 by rfl,zero_add,zero_add] at spec
        rw [if_pos e]
        exact (gift_iff_three _).mp spec.symm
      · have h1 : (i-1)%3=1 := by omega
        simp [h1] at q
        rw [at_valid f prev] at q
        have adj : G.Adj ⟨i-1,prev⟩ ⟨i,hi⟩ := pathGraph_adj.mpr (.inl (by change i-1+1=i; omega))
        rw [if_neg (by omega),at_valid f hi]
        exact stepzero adj (by omega)
  have nmod : n%3=0 := by
    have lastp := pattern (n-1) (by omega)
    rw [at_valid f (by omega : n-1<n),show (⟨n-1,by omega⟩ : Fin n)=right by rfl,rz] at lastp
    have no2 : n%3≠2 := by
      intro e
      have z : (n-1)%3=1 := by omega
      simp [z] at lastp
    have no1 : n%3≠1 := by
      intro e
      have prevp := pattern (n-2) (by omega)
      have z : (n-2)%3≠1 := by omega
      rw [if_neg z,at_valid f (by omega : n-2<n)] at prevp
      rcases dr.2.1 right rz with ⟨v,adj,eq⟩|⟨a,b,ab,va,vb,_,_⟩
      · have e' := last_neighbor hn v adj
        rw [e',prevp] at eq
        contradiction
      · exact ab ((last_neighbor hn a va).trans (last_neighbor hn b vb).symm)
    omega
  exact ⟨nmod,fun i=>by simpa [at_valid f i.isLt] using pattern i.val i.isLt⟩

#print axioms equality_pattern
end DoubleRomanPathRigidity
