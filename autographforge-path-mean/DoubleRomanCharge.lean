import RomanDiameter

open Finset SimpleGraph
open RomanDiameter (DoubleRoman doubleRomanNumber)
open scoped BigOperators

namespace DoubleRomanCharge
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def own (x : ℕ) : ℕ := if x=0 then 0 else 2
def gift (x : ℕ) : ℕ := if x=3 then 2 else if x=2 then 1 else 0

def received (f : V→ℕ) (v : V) : ℕ :=
  own (f v)+∑ u∈G.neighborFinset v,gift (f u)

def sent (f : V→ℕ) (v : V) : ℕ :=
  own (f v)+G.degree v*gift (f v)

theorem receipt_at_least_two {f : V→ℕ} (dr : DoubleRoman G f) (v : V) :
    2≤received G f v := by
  unfold received
  by_cases z : f v=0
  · rw [z]
    simp only [own,if_pos rfl,zero_add]
    rcases dr.2.1 v z with ⟨u,uv,e⟩|⟨a,b,ab,av,bv,ea,eb⟩
    · have u := single_le_sum (f:=fun x=>gift (f x)) (fun _ _ => Nat.zero_le _)
        ((mem_neighborFinset G v u).mpr uv.symm)
      simpa [gift,e] using u
    · have sub : ({a,b}:Finset V)⊆G.neighborFinset v := by
        intro p hp
        rcases (show p=a ∨ p=b by simpa using hp) with r|r
        · exact r.symm ▸ (mem_neighborFinset G v a).mpr av.symm
        · exact r.symm ▸ (mem_neighborFinset G v b).mpr bv.symm
      have bound := sum_le_sum_of_subset_of_nonneg (f:=fun x=>gift (f x)) sub
        (fun _ _ _=>Nat.zero_le _)
      simpa [sum_pair ab,gift,ea,eb] using bound
  · simp [own,z]

theorem sent_bound (cap : ∀ v,G.degree v≤2) {f : V→ℕ} (dr : DoubleRoman G f) (v : V) :
    sent G f v≤2*f v := by
  have b := dr.1 v
  have p := cap v
  have h : f v=0 ∨ f v=1 ∨ f v=2 ∨ f v=3 := by omega
  rcases h with e|e|e|e <;> simp [sent,own,gift,e] <;> omega

theorem conservation (f : V→ℕ) : (∑ v,received G f v)=∑ v,sent G f v := by
  unfold received sent
  rw [sum_add_distrib,sum_add_distrib]
  congr 1
  have neighbors (v : V) : G.neighborFinset v=univ.filter (G.Adj v) := by ext u; simp
  simp_rw [neighbors,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp_rw [G.adj_comm (v:=v)]
  rw [←sum_filter,←neighbors,sum_const,Nat.nsmul_eq_mul,card_neighborFinset_eq_degree]

theorem weight_lower (cap : ∀ v,G.degree v≤2) {f : V→ℕ} (dr : DoubleRoman G f) :
    Fintype.card V≤∑ v,f v := by
  have one : (∑ _v : V,(2:ℕ))≤∑ v,received G f v :=
    sum_le_sum fun v _=>receipt_at_least_two G dr v
  have two : (∑ v,sent G f v)≤∑ v,2*f v :=
    sum_le_sum fun v _=>sent_bound G cap dr v
  rw [sum_const,Nat.nsmul_eq_mul,card_univ,conservation] at one
  rw [←mul_sum] at two
  omega

private theorem all_eq_of_sum {f g : V→ℕ} (h : ∀ v,f v≤g v)
    (eq : (∑ v,f v)=∑ v,g v) (v : V) : f v=g v := by
  apply le_antisymm (h v)
  by_contra! bad
  have lt : (∑ v,f v)<∑ v,g v := sum_lt_sum (fun i _=>h i) ⟨v,mem_univ _,bad⟩
  omega

theorem equality_forces {f : V→ℕ} (cap : ∀ v,G.degree v≤2)
    (dr : DoubleRoman G f) (e : (∑ v,f v)=Fintype.card V) :
    (∀ v,received G f v=2) ∧ ∀ v,sent G f v=2*f v := by
  have one : (∑ _v : V,(2:ℕ))≤∑ v,received G f v :=
    sum_le_sum fun v _=>receipt_at_least_two G dr v
  have two : (∑ v,sent G f v)≤∑ v,2*f v :=
    sum_le_sum fun v _=>sent_bound G cap dr v
  have same : (∑ v,received G f v)=∑ v,sent G f v := conservation G f
  have balance : (∑ _v : V,(2:ℕ))=∑ v,2*f v := by
    rw [←mul_sum,e,sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm]
  have q : (∑ _v : V,(2:ℕ))=∑ v,received G f v := by omega
  have r : (∑ v,sent G f v)=∑ v,2*f v := by omega
  exact ⟨fun v=>(all_eq_of_sum (receipt_at_least_two G dr) q v).symm,
    all_eq_of_sum (sent_bound G cap dr) r⟩

theorem neighbor_gift_le_received {f : V→ℕ} {u v : V} (uv : G.Adj u v) :
    own (f v)+gift (f u)≤received G f v := by
  unfold received
  exact Nat.add_le_add_left
    (single_le_sum (f:=fun x=>gift (f x)) (fun _ _=>Nat.zero_le _)
      ((mem_neighborFinset G v u).mpr uv.symm)) _

theorem equality_no_adjacent_positive {f : V→ℕ} (dr : DoubleRoman G f)
    (hit : ∀ v,received G f v=2) {u v : V} (uv : G.Adj u v) (high : 2≤f u) :
    f v=0 := by
  have bound := neighbor_gift_le_received G (f:=f) uv
  rw [hit] at bound
  have gu : 0<gift (f u) := by
    obtain x|x : f u=2 ∨ f u=3 := by have := dr.1 u; omega
    all_goals simp [gift,x]
  by_contra ne
  simp [own,ne] at bound
  omega

theorem equality_no_ones {f : V→ℕ} (dr : DoubleRoman G f)
    (hit : ∀ v,received G f v=2) (v : V) : f v≠1 := by
  intro one
  obtain ⟨u,uv,hu⟩ := dr.2.2 v one
  have q := equality_no_adjacent_positive G dr hit uv hu
  omega

theorem equality_degree_two {f : V→ℕ} (dr : DoubleRoman G f)
    (hit : ∀ v,sent G f v=2*f v) {v : V} (h : 2≤f v) : G.degree v=2 := by
  have eq := hit v
  have hi := dr.1 v
  obtain h|h : f v=2 ∨ f v=3 := by omega
  all_goals simp [sent,own,gift,h] at eq
  all_goals omega

#print axioms equality_forces
end DoubleRomanCharge
