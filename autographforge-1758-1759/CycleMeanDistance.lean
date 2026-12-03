import EulerianSubcubicTriameter
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CompleteCycle
open Finset SimpleGraph
open scoped BigOperators

def distanceSum (n : ℕ) := ∑ j ∈ range n,min j (n-j)

theorem distance_sum_split {n m s : ℕ} (hs : n=m+s) (lo : ∀ j<m,j≤n-j)
    (hi : ∀ j<s,n-(m+j)≤m+j) :
    distanceSum n*2=m*(m-1)+s*(s-1)+2*s := by
  unfold distanceSum
  rw [hs,sum_range_add]
  have first : (∑ j∈range m,min j (m+s-j))=∑ j∈range m,j := by
    apply sum_congr rfl
    intro j hj
    exact min_eq_left (hs ▸ lo j (mem_range.mp hj))
  have second : (∑ j∈range s,min (m+j) (m+s-(m+j))) =
      (∑ j∈range s,j)+s := by
    calc
      _ = ∑ j∈range s,((s-1-j)+1) := by
        apply sum_congr rfl
        intro j hj
        have b := mem_range.mp hj
        rw [min_eq_right (hs ▸ hi j b)]
        omega
      _ = _ := by rw [sum_add_distrib,sum_range_reflect (fun j : ℕ => j) s]; simp
  rw [first,second,add_mul,add_mul,sum_range_id_mul_two,sum_range_id_mul_two]
  omega

theorem distance_sum_even (q : ℕ) (pos : 0<q) : distanceSum (2*q)=q*q := by
  have e := distance_sum_split (n:=2*q) (m:=q+1) (s:=q-1)
    (by omega) (fun j h=>by omega) (fun j h=>by omega)
  have pred : q-1+1=q := by omega
  have prod : (q-1)*(q-1-1)+2*(q-1)=(q-1)*q := by
    by_cases h : q=1
    · simp [h]
    · have e' : q-1-1+2=q := by omega
      calc
        _ = (q-1)*(q-1-1+2) := by ring
        _ = _ := by rw [e']
  rw [Nat.add_sub_cancel,add_assoc,prod,←add_mul] at e
  have eq : q+1+(q-1)=2*q := by omega
  rw [eq] at e
  have step : 2*q*q=q*q*2 := by ring
  rw [step] at e
  omega

theorem distance_sum_odd (q : ℕ) : distanceSum (2*q+1)=q*(q+1) := by
  have e := distance_sum_split (n:=2*q+1) (m:=q+1) (s:=q)
    (by omega) (fun j h=>by omega) (fun j h=>by omega)
  have prod : q*(q-1)+2*q=q*(q+1) := by
    cases q with
    | zero => decide
    | succ q => simp; ring
  rw [Nat.add_sub_cancel,add_assoc,prod,mul_comm (q+1),←mul_two] at e
  omega

theorem distance_row_cycle {k : ℕ} (a : CV k) :
    (∑ b : CV k,(cycleGraph (k+3)).dist a b)=distanceSum (k+3) := by
  have E : (∑ b : CV k,gap (b-a))=∑ b : CV k,gap b :=
    (Equiv.subRight a).sum_comp gap
  simp_rw [cyclic_metric,cyclicDistance]
  rw [E]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ=>min j (k+3-j)) (k+3)

noncomputable def meanDistance {V : Type*} [Fintype V] (G : SimpleGraph V) : ℚ :=
  (∑ a : V,∑ b : V,G.dist a b : ℕ) /
    (Fintype.card V * (Fintype.card V-1) : ℕ)

theorem meanDistance_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (F : G ≃g H) :
    meanDistance G=meanDistance H := by
  unfold meanDistance
  rw [Fintype.card_congr F.toEquiv]
  congr 1
  congr 1
  have row (x : V) : (∑ y : V,G.dist x y)=∑ y : W,H.dist (F x) y := by
    calc
      _ = ∑ y : V,H.dist (F x) (F y) := sum_congr rfl fun y _=>(iso_dist F x y).symm
      _ = _ := F.toEquiv.sum_comp _
  simp_rw [row]
  exact F.toEquiv.sum_comp (fun x : W => ∑ y : W,H.dist x y)

theorem meanDistance_cycle (k : ℕ) :
    meanDistance (cycleGraph (k+3)) = (distanceSum (k+3) : ℚ)/(k+2) := by
  unfold meanDistance
  simp_rw [distance_row_cycle]
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  have h (k : ℕ) : k+3-1=k+2 := by omega
  rw [h]
  push_cast
  field_simp

/-- The sum of the t largest degrees is also the largest degree sum
of a t-element vertex subset. -/
noncomputable def subTotal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  sInf {t | ∃ S : Finset V,S.card=t ∧ Fintype.card V≤∑ v∈S,G.degree v}

theorem subTotal_degree_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (deg : ∀ v,G.degree v=2) :
    subTotal G=(Fintype.card V+1)/2 := by
  classical
  let n := Fintype.card V
  let t := (n+1)/2
  have sumDeg (S : Finset V) : (∑ v∈S,G.degree v)=2*S.card := by simp [deg,Nat.mul_comm]
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset V)) (n:=t) (by simp [t,n]; omega)
  let L : Set ℕ := {t | ∃ S : Finset V,S.card=t ∧ Fintype.card V≤∑ v∈S,G.degree v}
  have ht : t∈L := ⟨S,sz,by rw [sumDeg,sz]; change n≤2*t; omega⟩
  apply le_antisymm (Nat.sInf_le ht)
  obtain ⟨B,b,e⟩ := Nat.sInf_mem (show L.Nonempty from ⟨t,ht⟩)
  change B.card=subTotal G at b
  rw [sumDeg,b] at e
  change t≤subTotal G
  change n≤2*subTotal G at e
  omega

theorem mean_half_subTotal_cycle (k : ℕ) :
    (((k+4)/2 : ℕ) : ℚ)/2 ≤ meanDistance (cycleGraph (k+3)) := by
  rw [meanDistance_cycle]
  let q := (k+3)/2
  have p : 0<q := by omega
  have hp : (0:ℚ)<k+2 := by positivity
  apply (le_div_iff₀ hp).mpr
  by_cases even : (k+3)%2=0
  · have n : k+3=2*q := by omega
    have q' : (k+4)/2=q := by omega
    rw [q',n,distance_sum_even _ p]
    push_cast
    have kk : (k:ℚ)+2=2*(q:ℚ)-1 := by
      have X : k+3=2*q := n
      have HH : (k:ℚ)+2+1=2*(q:ℚ) := by exact_mod_cast (show k+2+1=2*q by omega)
      linarith
    rw [kk]
    have m : (0:ℚ)≤q := Nat.cast_nonneg q
    nlinarith
  · have n : k+3=2*q+1 := by omega
    have q' : (k+4)/2=q+1 := by omega
    rw [q',n,distance_sum_odd]
    push_cast
    have kk : (k:ℚ)+2=2*(q:ℚ) := by exact_mod_cast (show k+2=2*q by omega)
    rw [kk]
    ring_nf
    exact le_rfl

theorem normalized1793 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (conn : G.Connected)
    (nt : 2≤Fintype.card V) (even : ∀ v,Even (G.degree v))
    (cap : ∀ v,G.degree v≤3) : (subTotal G : ℚ)/2≤meanDistance G := by
  obtain ⟨k,⟨F⟩⟩ := nontrivial_eulerian_subcubic_iso G conn nt even cap
  have deg (v : V) : G.degree v=2 := by
    obtain ⟨x,rfl⟩ := F.surjective v
    rw [F.degree_eq,cycleGraph_degree_three_le]
  have order : Fintype.card V=k+3 := by
    rw [←Fintype.card_congr F.toEquiv,Fintype.card_fin]
  rw [subTotal_degree_two G deg,order,←meanDistance_iso F]
  exact mean_half_subTotal_cycle k

#print axioms normalized1793
end CompleteCycle
