import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-! A finite periodic sieve for MO-214595. This does not resolve its
surviving exponent classes. -/
namespace PrimeQuadCover
open Finset

def residue (p : ℕ) : ℕ → ℕ
  | 0 => 10 % p
  | r+1 => (residue p r * residue p r) % p

theorem residue_eq (p r : ℕ) : residue p r = 10^(2^r) % p := by
  induction r with
  | zero => simp [residue]
  | succ r ih =>
    rw [residue,ih,show 2^(r+1)=2^r*2 by rw [pow_succ],pow_mul,pow_two]
    exact (Nat.mul_mod _ _ _).symm

theorem repeats_at (p base d : ℕ) (h : residue p (base+d)=residue p base) (n : ℕ) :
    residue p (base+n+d)=residue p (base+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e₁ : base+(n+1)+d=base+n+d+1 := by omega
    have e₂ : base+(n+1)=base+n+1 := by omega
    rw [e₁,e₂,residue,residue,ih]

theorem reduce_period (p base d : ℕ) (h : residue p (base+d)=residue p base) (n : ℕ) :
    residue p (base+n)=residue p (base+n%d) := by
  have H (j k : ℕ) : residue p (base+j+d*k)=residue p (base+j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ]
      calc residue p (base+j+(d*k+d)) = residue p (base+(j+d*k)+d) := by congr 1; omega
        _ = residue p (base+(j+d*k)) := repeats_at p base d h (j+d*k)
        _ = residue p (base+j) := by simpa [Nat.add_assoc] using ih
  have e : base+n=base+n%d+d*(n/d) := by
    have := Nat.mod_add_div n d
    omega
  exact (congrArg (residue p) e).trans (H (n%d) (n/d))

structure Rule where
  p : ℕ
  d : ℕ
  j : ℕ
  k : ℕ

def rules : Fin 10 → Rule :=
  ![⟨7,2,0,3⟩,⟨19,6,5,3⟩,⟨113,3,1,7⟩,⟨103,8,1,3⟩,
    ⟨149,36,0,7⟩,⟨149,36,3,9⟩,⟨23,10,5,7⟩,⟨6571,36,33,3⟩,
    ⟨1087,180,159,3⟩,⟨17669,45,39,7⟩]

private def Valid (x : Rule) : Prop :=
  1 < x.p ∧ x.p < 100000 ∧ 0 < x.d ∧ x.d∣360 ∧
  x.k∈({1,3,7,9}:Finset ℕ) ∧
  residue x.p (360+x.d)=residue x.p 360 ∧
  (residue x.p (360+x.j)+x.k)%x.p=0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem rules_valid : ∀ i : Fin 10, Valid (rules i) := by unfold Valid; decide

def covered (z : Fin 360) : Bool :=
  (List.finRange 10).any fun i => z.val%(rules i).d == (rules i).j

def excludedClasses : Finset (Fin 360) := univ.filter (fun z => covered z = true)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exact_period_count : excludedClasses.card=339 := by decide

set_option maxRecDepth 10000 in
private theorem residue_in_rule (x : Rule) (hv : Valid x) {r : ℕ}
    (hr : 360≤r) (matchClass : r%x.d=x.j) :
    x.p ∣ 10^(2^r)+x.k := by
  obtain ⟨hp,hp',hd,hdvd,hk,hper,hzero⟩ := hv
  let n := r-360
  have en : r=360+n := by dsimp [n]; omega
  have base : 360%x.d=0 := Nat.mod_eq_zero_of_dvd hdvd
  have hm : n%x.d=x.j := by
    conv at matchClass => lhs; rw [en,Nat.add_mod,base,zero_add,Nat.mod_mod]
    exact matchClass
  have eqr : residue x.p r=residue x.p (360+x.j) := by
    rw [en,reduce_period x.p 360 x.d hper n,hm]
  apply Nat.dvd_of_mod_eq_zero
  have he : (10^(2^r)+x.k)%x.p =
      (residue x.p r+x.k)%x.p := by
    rw [residue_eq]
    conv_lhs => rw [Nat.add_mod]
    conv_rhs => rw [Nat.add_mod,Nat.mod_mod]
  rw [he,eqr]
  exact hzero

theorem rejects_covered {r : ℕ} (hr : 360≤r)
    (hh : (⟨r%360,Nat.mod_lt _ (by decide)⟩ : Fin 360)∈excludedClasses) :
    ∃ k∈({1,3,7,9}:Finset ℕ), ¬ (10^(2^r)+k).Prime := by
  have h : covered ⟨r%360,Nat.mod_lt _ (by decide)⟩=true := (mem_filter.mp hh).2
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  let x := rules i
  have vh := rules_valid i
  have hit : r%x.d=x.j := by
    have hh : (r%360)%x.d=x.j := beq_iff_eq.mp hi
    rwa [Nat.mod_mod_of_dvd _ vh.2.2.2.1] at hh
  have dvd := residue_in_rule x vh hr hit
  have kp := vh.2.2.2.2.1
  have hp : 1 < x.p := vh.1
  have hp' : x.p < 100000 := vh.2.1
  have powlow : (10:ℕ)^5 ≤ 10^(2^r) := by
    apply Nat.pow_le_pow_right (by decide)
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤r by omega)
    omega
  change 100000 ≤ 10^(2^r) at powlow
  refine ⟨x.k,kp,?_⟩
  intro prime
  have h' := (Nat.dvd_prime prime).mp dvd
  rcases h' with one|eq <;> omega

#print axioms exact_period_count
#print axioms rejects_covered
end PrimeQuadCover
