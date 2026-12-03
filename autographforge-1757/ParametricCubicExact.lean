import ParametricCubicTriameter

namespace ParametricDiamond
open Finset SimpleGraph
set_option linter.style.haveILetI false
set_option maxHeartbeats 10000000

private def tileChoice (i : Fin 3) : Fin 8 := if i.val=0 then 1 else if i.val=1 then 4 else 7
private def capChoice (i : Fin 2) : Fin 5 := if i.val=0 then 1 else 2
private theorem tileChoice_inj : Function.Injective tileChoice := by decide +kernel
private theorem capChoice_inj : Function.Injective capChoice := by decide +kernel
private theorem tileChoice_noedge : ∀ i j : Fin 3,¬tile.Adj (tileChoice i) (tileChoice j) := by decide +kernel
private theorem capChoice_noedge : ∀ i j : Fin 2,¬endcap.Adj (capChoice i) (capChoice j) := by decide +kernel
private theorem tileChoice_away : ∀ i : Fin 3,tileChoice i≠0 := by decide +kernel
private theorem capChoice_away : ∀ i : Fin 2,capChoice i≠0 := by decide +kernel

private def chooseVertex : (m : ℕ)→Code m→Arm m
  | 0,i=>capChoice i
  | _+1,.inl i=>.inl (tileChoice i)
  | m+1,.inr i=>.inr (chooseVertex m i)

private theorem iv_inj (m : ℕ) : Function.Injective (chooseVertex m) := by
  induction m with
  | zero => exact capChoice_inj
  | succ k h =>
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (tileChoice_inj (Sum.inl.inj eq))
    · cases eq
    · cases eq
    · exact congrArg Sum.inr (h (Sum.inr.inj eq))

private theorem iv_away (m : ℕ) (i : Code m) : chooseVertex m i≠port m := by
  cases m with
  | zero => exact capChoice_away i
  | succ k =>
    rcases i with a|a
    · exact fun e=>tileChoice_away a (Sum.inl.inj e)
    · intro e; cases e

private theorem iv_noedge (m : ℕ) (i j : Code m) :
    ¬(armGraph m).Adj (chooseVertex m i) (chooseVertex m j) := by
  induction m with
  | zero => exact capChoice_noedge _ _
  | succ k ih =>
    rcases i with i|i <;> rcases j with j|j
    · exact tileChoice_noedge _ _
    · intro e
      exact iv_away k j e.2
    · intro e
      exact iv_away k i e.2
    · exact ih i j

private def chooseHub (m : ℕ) : Option (Fin 3×Code m)→Hub m
  | none=>none
  | some (i,v)=>some (i,chooseVertex m v)

theorem hub_independence_exact (m : ℕ) : (hub m).indepNum=9*m+7 := by
  have inj : Function.Injective (chooseHub m) := by
    rintro (_|⟨i,a⟩) (_|⟨j,b⟩) e
    · rfl
    · cases e
    · cases e
    · have eq := Option.some.inj e
      have ij : i=j := congrArg Prod.fst eq
      have ab : a=b := iv_inj m (congrArg Prod.snd eq)
      subst j b
      rfl
  have no (a b : Option (Fin 3×Code m)) : ¬(hub m).Adj (chooseHub m a) (chooseHub m b) := by
    rcases a with _|⟨i,a⟩ <;> rcases b with _|⟨j,b⟩
    · exact id
    · exact iv_away m b
    · exact iv_away m a
    · exact fun e=>iv_noedge m a b e.2
  let D := univ.map ⟨chooseHub m,inj⟩
  have ind : (hub m).IsIndepSet (D : Set (Hub m)) := by
    intro a ha b hb _ e
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := mem_map.mp hb
    exact no x y e
  have lower := ind.card_le_indepNum
  have size : D.card=9*m+7 := by
    simp only [D,card_map,card_univ,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,code_card]
    omega
  rw [size] at lower
  exact le_antisymm (hub_independence_upper m) lower

theorem arm_order (m : ℕ) : Fintype.card (Arm m)=8*m+5 := by
  induction m with
  | zero => decide
  | succ k ih =>
    change Fintype.card (Fin 8⊕Arm k)=8*(k+1)+5
    rw [Fintype.card_sum,Fintype.card_fin,ih]
    omega

theorem hub_order (m : ℕ) : Fintype.card (Hub m)=24*m+16 := by
  simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,arm_order]
  omega

#print axioms hub_independence_exact
#print axioms hub_order
end ParametricDiamond
