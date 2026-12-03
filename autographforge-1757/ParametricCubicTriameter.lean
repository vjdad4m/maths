import ParametricDiamondArms
import TriangleFreeTriameter
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith

namespace ParametricDiamond
open Finset SimpleGraph
open scoped BigOperators
set_option linter.style.haveILetI false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

abbrev Hub (m : ℕ) := Option (Fin 3×Arm m)
private def hubAdj {m : ℕ} : Hub m→Hub m→Prop
  | none,none=>False
  | none,some (_,a)=>a=port m
  | some (_,a),none=>a=port m
  | some (i,a),some (j,b)=>i=j ∧ (armGraph m).Adj a b

private instance {m : ℕ} (x y : Hub m) : Decidable (hubAdj x y) := by
  rcases x with _|⟨i,a⟩ <;> rcases y with _|⟨j,b⟩ <;> unfold hubAdj <;> infer_instance

def hub (m : ℕ) : SimpleGraph (Hub m) where
  Adj := hubAdj
  symm := ⟨by
    rintro (_|⟨i,a⟩) (_|⟨j,b⟩) e
    · exact e
    · exact e
    · exact e
    · exact ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨by
    rintro (_|⟨i,a⟩) e
    · exact e
    · exact (armGraph m).loopless.irrefl a e.2⟩

instance (m : ℕ) : DecidableRel (hub m).Adj := fun _ _=>inferInstanceAs (Decidable (hubAdj _ _))

private def insertArm (m : ℕ) (i : Fin 3) : armGraph m →g hub m :=
  ⟨fun v=>some (i,v),fun e=>⟨rfl,e⟩⟩

theorem hub_connected (m : ℕ) : (hub m).Connected := by
  have arrive : ∀ v : Hub m,(hub m).Reachable none v := by
    rintro (_|⟨i,a⟩)
    · exact .rfl
    · have bridge : (hub m).Adj none (some (i,port m)) := rfl
      exact bridge.reachable.trans (((arm_connected m) (port m) a).map (insertArm m i))
  exact ⟨fun x y=>(arrive x).symm.trans (arrive y)⟩

theorem hub_cubic (m : ℕ) (v : Hub m) : (hub m).degree v=3 := by
  rw [degree_as_sum,Fintype.sum_option,Fintype.sum_prod_type]
  rcases v with _|⟨i,v⟩
  · change 0+(∑ i : Fin 3,∑ w : Arm m,if w=port m then (1:ℕ) else 0)=3
    simp
  · change (if v=port m then (1:ℕ) else 0)+(∑ j : Fin 3,∑ w : Arm m,
        if i=j ∧ (armGraph m).Adj v w then (1:ℕ) else 0)=3
    have eq (j : Fin 3) :
        (∑ w : Arm m,if i=j ∧ (armGraph m).Adj v w then (1:ℕ) else 0) =
          if i=j then ∑ w : Arm m,if (armGraph m).Adj v w then (1:ℕ) else 0 else 0 := by
      by_cases e : i=j <;> simp [e]
    simp_rw [eq]
    simp only [Finset.sum_ite_eq,mem_univ,if_true]
    rw [←degree_as_sum,arm_degree]
    split <;> decide

private def hubCode (m : ℕ) : Hub m→Option (Fin 3×Code m)
  | none=>none
  | some (i,v)=>some (i,armCode m v)

theorem hub_independence_upper (m : ℕ) : (hub m).indepNum≤9*m+7 := by
  obtain ⟨S,s⟩ := (hub m).exists_isNIndepSet_indepNum
  let f (v : S) := hubCode m v.val
  have injective : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    by_contra ne
    have adj : (hub m).Adj x.val y.val := by
      have e : hubCode m x.val=hubCode m y.val := h
      obtain ⟨u,uu⟩ := x
      obtain ⟨v,vv⟩ := y
      change hubCode m u=hubCode m v at e
      change u≠v at ne
      change (hub m).Adj u v
      rcases u with _|⟨i,a⟩ <;> rcases v with _|⟨j,b⟩
      · exact (ne rfl).elim
      · cases e
      · cases e
      · have pair := Option.some.inj (show some (i,armCode m a)=some (j,armCode m b) from e)
        have q : i=j := congrArg Prod.fst pair
        subst j
        exact ⟨rfl,arm_cliques m a b (fun e=>ne (congrArg (fun t=>some (i,t)) e))
          (congrArg Prod.snd pair)⟩
    exact s.isIndepSet x.prop y.prop ne adj
  have h := Fintype.card_le_of_injective f injective
  rw [Fintype.card_coe,s.card_eq,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,code_card] at h
  omega

private def signed (m : ℕ) (l r : Fin 3) : Hub m→ℤ
  | none=>0
  | some (i,v)=> if i=l then -((mark m v : ℤ)+1)
    else if i=r then (mark m v : ℤ)+1 else 0

private theorem signed_step (m : ℕ) (l r : Fin 3) (x y : Hub m) (e : (hub m).Adj x y) :
    signed m l r y≤signed m l r x+1 := by
  rcases x with _|⟨i,a⟩ <;> rcases y with _|⟨j,b⟩
  · exact e.elim
  · have eq : b=port m := e
    subst b
    simp only [signed,mark_port,Nat.cast_zero]
    split <;> (try split) <;> omega
  · have eq : a=port m := e
    subst a
    simp only [signed,mark_port,Nat.cast_zero]
    split <;> (try split) <;> omega
  · have p : i=j ∧ (armGraph m).Adj a b := e
    obtain ⟨rfl,ab⟩ := p
    have go := arm_step m a b ab
    have back := arm_step m b a ab.symm
    simp only [signed]
    by_cases il : i=l
    · simp only [if_pos il]
      omega
    · by_cases ir : i=r
      · simp only [if_neg il,if_pos ir]
        omega
      · simp [il,ir]

private theorem walk_steps (m : ℕ) (l r : Fin 3) {x y : Hub m} (p : (hub m).Walk x y) :
    signed m l r y≤signed m l r x+(p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons e w ih =>
    have j := signed_step m l r _ _ e
    simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

private def extreme (m : ℕ) (i : Fin 3) : Hub m := some (i,endV m)

private theorem length_between (m : ℕ) {i j : Fin 3} (ij : i≠j) :
    12*m+6≤(hub m).dist (extreme m i) (extreme m j) := by
  obtain ⟨p,len⟩ := (hub_connected m (extreme m i) (extreme m j)).exists_walk_length_eq_dist
  have s := walk_steps m i j p
  rw [len] at s
  simp [extreme,signed,ij.symm,mark_end] at s
  unfold extreme
  omega

theorem triameter_lower (m : ℕ) : 36*m+18≤TriangleFreeTriameter.triameter (hub m) := by
  have A : 12*m+6≤(hub m).dist (extreme m (0:Fin 3)) (extreme m 1) := length_between m (by decide)
  have B : 12*m+6≤(hub m).dist (extreme m (0:Fin 3)) (extreme m 2) := length_between m (by decide)
  have C : 12*m+6≤(hub m).dist (extreme m (1:Fin 3)) (extreme m 2) := length_between m (by decide)
  have inj : Function.Injective (extreme m) := by
    intro a b h
    exact congrArg Prod.fst (Option.some.inj h)
  have both := TriangleFreeTriameter.le_triameter (hub m)
    (a:=extreme m (0:Fin 3)) (b:=extreme m 1) (c:=extreme m 2)
    (fun e=>(by decide : (0:Fin 3)≠1) (inj e))
    (fun e=>(by decide : (0:Fin 3)≠2) (inj e))
    (fun e=>(by decide : (1:Fin 3)≠2) (inj e))
  omega

theorem no_additive_repair (K : ℕ) :
    ∃ m, 3*(hub m).indepNum+K<TriangleFreeTriameter.triameter (hub m) := by
  refine ⟨K+1,?_⟩
  have lo := triameter_lower (K+1)
  have hi := hub_independence_upper (K+1)
  omega

/-- Every proposed rational coefficient p/q below four fails, even after
adding an arbitrary fixed allowance K/q. -/
theorem no_slope_below_four (p q K : ℕ) (smaller : p<4*q) :
    ∃ m, p*(hub m).indepNum+K<q*TriangleFreeTriameter.triameter (hub m) := by
  let m := 7*p+K+1
  refine ⟨m,?_⟩
  have h : p+1≤4*q := by omega
  have scaled := Nat.mul_le_mul_right (9*m) h
  have lo := Nat.mul_le_mul_left q (triameter_lower m)
  have hi := Nat.mul_le_mul_left p (hub_independence_upper m)
  have mval : 7*p+K+1=m := rfl
  nlinarith

#print axioms no_slope_below_four
#print axioms hub_connected
#print axioms hub_cubic
#print axioms hub_independence_upper
#print axioms triameter_lower
#print axioms no_additive_repair
end ParametricDiamond
