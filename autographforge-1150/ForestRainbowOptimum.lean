import AllColorSharpness
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact optimal triameter factors, expressed using the actual minimum
labeling weight and maximum over triples of distinct vertices. -/
namespace TreeTriameter.SetLabels
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def dominationNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {n | ∃ f : V→Finset (Fin k),(∑ x,(f x).card)=n ∧ DegreeTwoRainbow.Rainbow G f}

noncomputable def triameter (G : SimpleGraph V) : ℕ :=
  let T := (univ : Finset (V×V×V)).filter (fun ⟨a,b,c⟩=>a≠b ∧ b≠c ∧ a≠c)
  T.sup (fun ⟨a,b,c⟩=>G.dist a b+G.dist b c+G.dist c a)

theorem triple_le_triameter (G : SimpleGraph V) {a b c : V}
    (ab : a≠b) (bc : b≠c) (ac : a≠c) :
    G.dist a b+G.dist b c+G.dist c a≤triameter G := by
  let T := (univ : Finset (V×V×V)).filter (fun ⟨a,b,c⟩=>a≠b ∧ b≠c ∧ a≠c)
  let stat : V×V×V→ℕ := fun ⟨a,b,c⟩=>G.dist a b+G.dist b c+G.dist c a
  have H : (a,b,c)∈T := mem_filter.mpr ⟨mem_univ _,ab,bc,ac⟩
  exact le_sup (f:=stat) H

theorem triameter_upper (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0<k) (acy : G.IsAcyclic) :
    factorDen k*triameter G≤factorNum k*dominationNumber G k := by
  classical
  let S : Set ℕ := {n | ∃ f : V→Finset (Fin k),(∑ x,(f x).card)=n ∧ DegreeTwoRainbow.Rainbow G f}
  let f0 : V→Finset (Fin k) := fun _=>{⟨0,hk⟩}
  have C : (∑ x,(f0 x).card)∈S := ⟨f0,rfl,fun _ e=>False.elim (singleton_ne_empty _ e)⟩
  obtain ⟨f,hf,hr⟩ := Nat.sInf_mem (s:=S) ⟨_,C⟩
  change _=dominationNumber G k at hf
  rw [←hf,Nat.mul_comm (factorDen k)]
  have pos : 0<factorDen k := by unfold factorDen; split <;> decide
  apply (Nat.le_div_iff_mul_le pos).mp
  unfold triameter
  apply Finset.sup_le
  rintro ⟨a,b,c⟩ _
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.mul_comm]
  exact upper_all_colors G hk acy hr a b c

theorem triameter_sharp {k p q : ℕ} (hk : 0<k)
    (h : factorDen k*p<factorNum k*q) :
    ∃ n : ℕ, (pathGraph (n+1)).IsAcyclic ∧
      p*dominationNumber (pathGraph (n+1)) k < q*triameter (pathGraph (n+1)) := by
  obtain ⟨n,a,b,c,f,acy,ab,bc,ac,hr,ineq⟩ := sharp_all_colors hk h
  let G := pathGraph (n+1)
  have D : dominationNumber G k≤∑ x,(f x).card := Nat.sInf_le ⟨f,rfl,hr⟩
  have B := triple_le_triameter G ab bc ac
  exact ⟨n,acy,((Nat.mul_le_mul_left p D).trans_lt ineq).trans_le (Nat.mul_le_mul_left q B)⟩

#print axioms triameter_upper
#print axioms triameter_sharp
end TreeTriameter.SetLabels
