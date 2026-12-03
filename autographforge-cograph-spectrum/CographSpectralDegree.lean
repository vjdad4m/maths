import CographSpectralOrder
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Finset Matrix Polynomial SimpleGraph
namespace CographSpectrum
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cross_lower_total_degree (A : Finset V)
    (join : ∀ u∈A, ∀ v∉A,G.Adj u v) :
    2*A.card*((univ : Finset V)\A).card≤∑ u,G.degree u := by
  let B := (univ : Finset V)\A
  have ca (u : V) (hu : u∈A) : B.card≤G.degree u := by
    rw [←G.card_neighborFinset_eq_degree u]
    apply Finset.card_le_card
    intro v hv
    exact (G.mem_neighborFinset u v).mpr (join u hu v (mem_sdiff.mp hv).2)
  have cb (u : V) (hu : u∈B) : A.card≤G.degree u := by
    rw [←G.card_neighborFinset_eq_degree u]
    apply Finset.card_le_card
    intro v hv
    exact (G.mem_neighborFinset u v).mpr (join v hv u (mem_sdiff.mp hu).2).symm
  have one : A.card*B.card≤∑ u∈A,G.degree u := by
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=A) fun u hu=>ca u hu)
  have two : B.card*A.card≤∑ u∈B,G.degree u := by
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=B) fun u hu=>cb u hu)
  have ab : (∑ u∈A,G.degree u)+(∑ u∈B,G.degree u)=∑ u,G.degree u := by
    have e := Finset.sum_sdiff (f:=fun u=>G.degree u) (Finset.subset_univ A)
    change (∑ u∈B,G.degree u)+(∑ u∈A,G.degree u)=_ at e
    simpa only [add_comm] using e
  change 2*A.card*B.card≤_
  rw [←ab]
  calc
    _ = A.card*B.card+B.card*A.card := by ring
    _ ≤ _ := Nat.add_le_add one two

private theorem positive_product_ge_sum_sub_one (a b : ℕ) (ap : 0<a) (bp : 0<b) :
    a+b-1≤a*b := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

theorem connected_cograph_degree_sum_ge (n2 : 2≤Fintype.card V) (con : G.Connected) (cog : IsCograph G) :
    2*(Fintype.card V-1)≤∑ u,G.degree u := by
  classical
  obtain ⟨x⟩ := con.nonempty
  obtain ⟨p,y,hx,hy,cross⟩ := CographResidue1816.join_at G n2 con cog x
  let A := univ.filter p
  let B := (univ : Finset V)\A
  have ap : 0<A.card := card_pos.mpr ⟨x,by simp [A,hx]⟩
  have bp : 0<B.card := card_pos.mpr ⟨y,by simp [A,B,hy]⟩
  have ab : A.card+B.card=Fintype.card V := by
    have t := card_sdiff_add_card_eq_card (subset_univ A)
    change B.card+A.card=(univ : Finset V).card at t
    rw [card_univ] at t
    omega
  have f := positive_product_ge_sum_sub_one A.card B.card ap bp
  rw [ab] at f
  have h := cross_lower_total_degree G A (fun u hu v hv=>cross u v
    (mem_filter.mp hu).2 (fun p=>hv (mem_filter.mpr ⟨mem_univ _,p⟩)))
  calc
    _ ≤ 2*(A.card*B.card) := Nat.mul_le_mul_left 2 f
    _ ≤ _ := by rw [←Nat.mul_assoc]; exact h

#print axioms connected_cograph_degree_sum_ge
end CographSpectrum
