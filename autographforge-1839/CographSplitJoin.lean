import ParametricDiamondArms
import CographDistances
import Mathlib.Tactic.Linarith

namespace CographSplitJoin
open SimpleGraph Finset

abbrev V (m : ℕ) := Fin 2 ⊕ ((Bool × Fin m) ⊕ Fin (m-1))

def core {m : ℕ} (a : Fin 2) : V m := .inl a
def bip {m : ℕ} (b : Bool) (a : Fin m) : V m := .inr (.inl (b,a))
def island {m : ℕ} (a : Fin (m-1)) : V m := .inr (.inr a)

def tag {m : ℕ} : V m→Fin 4
  | .inl _=>0
  | .inr (.inl (false,_))=>1
  | .inr (.inl (true,_))=>2
  | .inr (.inr _)=>3

def tagAdj (a b : Fin 4) : Prop :=
  a=0 ∨ b=0 ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=1)

instance (a b : Fin 4) : Decidable (tagAdj a b) := by unfold tagAdj; infer_instance

def G (m : ℕ) : SimpleGraph (V m) where
  Adj x y := x≠y ∧ tagAdj (tag x) (tag y)
  symm := ⟨fun a b e=>⟨e.1.symm,(by decide +kernel :
    ∀ x y,tagAdj x y → tagAdj y x) _ _ e.2⟩⟩
  loopless := ⟨fun _ e=>e.1 rfl⟩
instance (m : ℕ) : DecidableRel (G m).Adj :=
  fun x y=>inferInstanceAs (Decidable (x≠y ∧ tagAdj (tag x) (tag y)))

theorem order (m : ℕ) (pos : 0<m) : Fintype.card (V m)=3*m+1 := by
  simp only [V,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem core_adj {m : ℕ} (a : Fin 2) (x : V m) (ne : core a≠x) : (G m).Adj (core a) x :=
  ⟨ne,Or.inl rfl⟩
theorem bip_adj {m : ℕ} (a b : Fin m) : (G m).Adj (bip false a) (bip true b) :=
  ⟨by simp [bip],Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩

theorem connected (m : ℕ) : (G m).Connected := by
  have reach (x : V m) : (G m).Reachable (core 0) x := by
    by_cases e : core 0=x
    · subst x; exact .rfl
    · exact (core_adj _ _ e).reachable
  exact ⟨fun x y=>(reach x).symm.trans (reach y)⟩

theorem cograph (m : ℕ) : CographDistances.Cograph (G m) := by
  intro a b c d ab bc cd ac bd
  by_cases h : a=c
  · subst c; exact cd
  by_cases j : b=d
  · subst d; exact ab
  have k : a≠d := fun e=>by subst d; exact ac cd.symm
  have tr : ∀ x y z w : Fin 4,tagAdj x y → tagAdj y z → tagAdj z w →
      ¬tagAdj x z → ¬tagAdj y w → tagAdj x w := by decide +kernel
  exact ⟨k,tr _ _ _ _ ab.2 bc.2 cd.2
    (fun e=>ac ⟨h,e⟩) (fun e=>bd ⟨j,e⟩)⟩

theorem deg_core {m : ℕ} (pos : 0<m) (a : Fin 2) : (G m).degree (core a)=3*m := by
  have h : (G m).IsUniversal (core a) := fun x ne=>core_adj a x ne
  have e := ((G m).degree_eq_card_sub_one (core a)).mpr h
  rw [order m pos] at e
  omega

private theorem degree_bip_adj {m : ℕ} (b : Bool) (a : Fin m) (v : V m) :
    (G m).Adj (bip b a) v ↔
      (∃ c : Fin 2,v=core c) ∨ ∃ j : Fin m,v=bip (!b) j := by
  rcases v with v|(⟨bb,j⟩|v) <;> cases b
  all_goals try cases bb
  all_goals simp [G,tagAdj,tag,bip,core]

private theorem degree_island_adj {m : ℕ} (a : Fin (m-1)) (v : V m) :
    (G m).Adj (island a) v ↔ ∃ c : Fin 2,v=core c := by
  rcases v with v|(⟨b,j⟩|v)
  all_goals try cases b
  all_goals simp [G,tagAdj,tag,island,core]

theorem deg_bip {m : ℕ} (b : Bool) (a : Fin m) : (G m).degree (bip b a)=m+2 := by
  rw [ParametricDiamond.degree_as_sum,Fintype.sum_sum_type]
  simp_rw [degree_bip_adj]
  simp only [V,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    core,bip,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq]
  cases b <;> simp [Nat.add_comm]

theorem deg_island {m : ℕ} (a : Fin (m-1)) : (G m).degree (island a)=2 := by
  rw [ParametricDiamond.degree_as_sum,Fintype.sum_sum_type]
  simp_rw [degree_island_adj]
  simp [core]

theorem eulerian {m : ℕ} (pos : 0<m) (ev : Even m) : ∀ v,Even ((G m).degree v) := by
  rintro (a|(⟨b,a⟩|a))
  · change Even ((G m).degree (core a))
    rw [deg_core pos]
    obtain ⟨k,e⟩ := ev
    exact ⟨3*k,by omega⟩
  · change Even ((G m).degree (bip b a))
    rw [deg_bip]
    obtain ⟨k,e⟩ := ev
    exact ⟨k+1,by omega⟩
  · change Even ((G m).degree (island a))
    rw [deg_island]
    decide

theorem degree_sum {m : ℕ} (pos : 0<m) :
    (∑ v : V m,(G m).degree v)=2*m*m+12*m-2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change ((∑ a : Fin 2,(G m).degree (core a))+
    ((∑ b : Bool,∑ a : Fin m,(G m).degree (bip b a))+
      ∑ a : Fin (m-1),(G m).degree (island a)))=_
  simp_rw [deg_core pos,deg_bip,deg_island]
  simp only [sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,Nat.nsmul_eq_mul]
  have e : 2*m*m+12*m=2*(3*m)+2*(m*(m+2))+2*m := by nlinarith
  rw [e]
  omega

#print axioms eulerian
#print axioms degree_sum
end CographSplitJoin
