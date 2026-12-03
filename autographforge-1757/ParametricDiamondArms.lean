import BranchAssembly
import Mathlib.Data.Fintype.Sum

/-! Parametric cubic extremizers for the triameter/independence slope. -/
namespace ParametricDiamond
open Finset SimpleGraph
open scoped BigOperators
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private def arcs {n : ℕ} (E : List (ℕ×ℕ)) (x y : Fin n) : Prop :=
  x≠y ∧ (E.contains (x.val,y.val) || E.contains (y.val,x.val))=true
private instance {n : ℕ} (E : List (ℕ×ℕ)) (x y : Fin n) : Decidable (arcs E x y) := by
  unfold arcs
  infer_instance
private def listGraph {n : ℕ} (E : List (ℕ×ℕ)) : SimpleGraph (Fin n) where
  Adj := arcs E
  symm := ⟨fun _ _ h=>⟨h.1.symm,by simpa only [Bool.or_comm] using h.2⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩
private instance {n : ℕ} (E : List (ℕ×ℕ)) : DecidableRel (listGraph (n:=n) E).Adj :=
  fun x y=>inferInstanceAs (Decidable (arcs E x y))

def tile : SimpleGraph (Fin 8) :=
  listGraph [(0,1),(0,2),(1,2),(1,3),(2,3),(3,4),(4,5),(4,6),(5,6),(5,7),(6,7)]
def endcap : SimpleGraph (Fin 5) :=
  listGraph [(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

instance : DecidableRel tile.Adj := inferInstanceAs (DecidableRel (listGraph _).Adj)
instance : DecidableRel endcap.Adj := inferInstanceAs (DecidableRel (listGraph _).Adj)

private theorem finite_connected_of_descent {n : ℕ} (G : SimpleGraph (Fin (n+1)))
    (step : ∀ v : Fin (n+1),v≠0 → ∃ u : Fin (n+1),u<v ∧ G.Adj v u) : G.Connected := by
  have r (k : ℕ) : ∀ v : Fin (n+1),v.val=k → G.Reachable 0 v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases z : v=0
      · subst v
        exact .rfl
      · obtain ⟨u,lt,vu⟩ := step v z
        have ul : u.val<k := hv ▸ lt
        exact (ih u.val ul u rfl).trans vu.symm.reachable
  exact ⟨fun u v=>(r u.val u rfl).symm.trans (r v.val v rfl)⟩

theorem tile_connected : tile.Connected := finite_connected_of_descent tile (by decide +kernel)
theorem cap_connected : endcap.Connected := finite_connected_of_descent endcap (by decide +kernel)
theorem degree_tile : ∀ v : Fin 8,tile.degree v=(if v=0 ∨ v=7 then 2 else 3) := by decide +kernel
theorem degree_cap : ∀ v : Fin 5,endcap.degree v=(if v=0 then 2 else 3) := by decide +kernel

abbrev tileMark (v : Fin 8) : ℕ := ([0,1,1,2,3,4,4,5]:List ℕ)[v.val]!
abbrev capMark (v : Fin 5) : ℕ := ([0,1,1,2,2]:List ℕ)[v.val]!
theorem tile_step : ∀ u v : Fin 8,tile.Adj u v → tileMark v≤tileMark u+1 := by decide +kernel
theorem cap_step : ∀ u v : Fin 5,endcap.Adj u v → capMark v≤capMark u+1 := by decide +kernel

def tileCode (v : Fin 8) : Fin 3 := if v.val≤2 then 0 else if v.val≤4 then 1 else 2
def capCode (v : Fin 5) : Fin 2 := if v.val=0 ∨ v.val=2 then 1 else 0
theorem tile_cliques : ∀ x y : Fin 8,x≠y → tileCode x=tileCode y → tile.Adj x y := by decide +kernel
theorem cap_cliques : ∀ x y : Fin 5,x≠y → capCode x=capCode y → endcap.Adj x y := by decide +kernel

def Arm : ℕ→Type | 0=>Fin 5 | m+1=>Fin 8⊕Arm m
def Code : ℕ→Type | 0=>Fin 2 | m+1=>Fin 3⊕Code m

instance armFinite : (m : ℕ)→Fintype (Arm m)
  | 0=>inferInstanceAs (Fintype (Fin 5))
  | m+1=>letI := armFinite m; inferInstanceAs (Fintype (Fin 8⊕Arm m))
instance armEq : (m : ℕ)→DecidableEq (Arm m)
  | 0=>inferInstanceAs (DecidableEq (Fin 5))
  | m+1=>letI := armEq m; inferInstanceAs (DecidableEq (Fin 8⊕Arm m))
instance codeFinite : (m : ℕ)→Fintype (Code m)
  | 0=>inferInstanceAs (Fintype (Fin 2))
  | m+1=>letI := codeFinite m; inferInstanceAs (Fintype (Fin 3⊕Code m))

theorem code_card (m : ℕ) : Fintype.card (Code m)=3*m+2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    change Fintype.card (Fin 3⊕Code k)=3*(k+1)+2
    rw [Fintype.card_sum,Fintype.card_fin,ih]
    omega

def port : (m : ℕ)→Arm m | 0=>(0:Fin 5) | _+1=>Sum.inl (0:Fin 8)
def endV : (m : ℕ)→Arm m | 0=>(3:Fin 5) | m+1=>Sum.inr (endV m)
def armGraph : (m : ℕ)→SimpleGraph (Arm m)
  | 0=>endcap
  | m+1=>CubicAttachment.BranchAssembly.join tile (armGraph m) (7:Fin 8) (port m)

instance armAdj : (m : ℕ)→DecidableRel (armGraph m).Adj
  | 0=>inferInstanceAs (DecidableRel endcap.Adj)
  | m+1=>letI := armAdj m; inferInstanceAs (DecidableRel
      (CubicAttachment.BranchAssembly.join tile (armGraph m) (7:Fin 8) (port m)).Adj)

theorem arm_connected (m : ℕ) : (armGraph m).Connected := by
  induction m with
  | zero => exact cap_connected
  | succ k ih =>
    exact CubicAttachment.BranchAssembly.join_connected tile (armGraph k) (7:Fin 8) (port k) tile_connected ih

def armCode : (m : ℕ)→Arm m→Code m
  | 0,v=>capCode v
  | _+1,.inl v=>.inl (tileCode v)
  | m+1,.inr v=>.inr (armCode m v)

theorem arm_cliques (m : ℕ) (x y : Arm m) (ne : x≠y) (h : armCode m x=armCode m y) :
    (armGraph m).Adj x y := by
  induction m with
  | zero => exact cap_cliques x y ne h
  | succ m ih =>
    rcases x with x|x <;> rcases y with y|y
    · exact tile_cliques x y (fun e=>ne (congrArg Sum.inl e)) (Sum.inl.inj h)
    · cases h
    · cases h
    · exact ih x y (fun e=>ne (congrArg Sum.inr e)) (Sum.inr.inj h)

def mark : (m : ℕ)→Arm m→ℕ
  | 0,v=>capMark v
  | _+1,.inl v=>tileMark v
  | m+1,.inr v=>6+mark m v

theorem mark_port (m : ℕ) : mark m (port m)=0 := by
  cases m <;> rfl

theorem mark_end (m : ℕ) : mark m (endV m)=6*m+2 := by
  induction m with
  | zero => rfl
  | succ k ih => change 6+mark k (endV k)=6*(k+1)+2; omega

theorem arm_step (m : ℕ) (x y : Arm m) (e : (armGraph m).Adj x y) :
    mark m y≤mark m x+1 := by
  induction m with
  | zero => exact cap_step _ _ e
  | succ m ih =>
    rcases x with x|x <;> rcases y with y|y
    · exact tile_step _ _ e
    · change x=(7:Fin 8) ∧ y=port m at e
      obtain ⟨rfl,rfl⟩ := e
      change 6+mark m (port m)≤5+1
      rw [mark_port]
    · change y=(7:Fin 8) ∧ x=port m at e
      obtain ⟨rfl,rfl⟩ := e
      change 5≤6+mark m (port m)+1
      omega
    · change 6+mark m y≤6+mark m x+1
      have le := ih x y e
      omega

theorem degree_as_sum {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (u : U) :
    G.degree u=∑ w : U,if G.Adj u w then (1:ℕ) else 0 := by
  rw [←card_neighborFinset_eq_degree,card_eq_sum_ones,←sum_filter]
  congr 1
  ext w
  simp only [G.mem_neighborFinset,mem_filter,mem_univ,true_and]

theorem arm_degree (m : ℕ) (x : Arm m) :
    (armGraph m).degree x=(if x=port m then 2 else 3) := by
  induction m with
  | zero => exact degree_cap x
  | succ k ih =>
    let J : SimpleGraph (Fin 8⊕Arm k) :=
      CubicAttachment.BranchAssembly.join tile (armGraph k) (7:Fin 8) (port k)
    letI : DecidableRel J.Adj := inferInstanceAs (DecidableRel
      (CubicAttachment.BranchAssembly.join tile (armGraph k) (7:Fin 8) (port k)).Adj)
    have proof (u : Fin 8⊕Arm k) :
        J.degree u=(if u=(Sum.inl (0:Fin 8) : Fin 8⊕Arm k) then 2 else 3) := by
      rw [degree_as_sum J,Fintype.sum_sum_type]
      rcases u with x|x
      · change (∑ v : Fin 8,if tile.Adj x v then (1:ℕ) else 0) +
          (∑ v : Arm k,if x=(7:Fin 8) ∧ v=port k then (1:ℕ) else 0) =
          (if (Sum.inl x : Fin 8⊕Arm k)=Sum.inl (0:Fin 8) then 2 else 3)
        rw [←degree_as_sum tile,degree_tile]
        by_cases h0 : x=0 <;> by_cases h7 : x=7 <;> simp_all
      · change (∑ v : Fin 8,if v=(7:Fin 8) ∧ x=port k then (1:ℕ) else 0) +
          (∑ v : Arm k,if (armGraph k).Adj x v then (1:ℕ) else 0)=3
        rw [←degree_as_sum (armGraph k),ih]
        by_cases h : x=port k <;> simp [h]
    exact proof x

#print axioms arm_connected
#print axioms arm_cliques
#print axioms arm_step
#print axioms arm_degree
end ParametricDiamond
