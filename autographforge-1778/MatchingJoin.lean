import ParametricDiamondArms
import PathMatchingCover
import Mathlib.Data.Fintype.Prod

/-! Join an arbitrary clique to a disjoint matching. -/
namespace MatchingJoin
open Finset SimpleGraph
open scoped BigOperators
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

abbrev V (k m : ℕ) := Fin k ⊕ (Fin m×Bool)

private def adjacent {k m : ℕ} : V k m→V k m→Prop
  | .inl a,.inl b=>a≠b
  | .inr (i,a),.inr (j,b)=>i=j ∧ a≠b
  | _,_=>True

private instance {k m : ℕ} (a b : V k m) : Decidable (adjacent a b) := by
  rcases a with a|⟨i,a⟩ <;> rcases b with b|⟨j,b⟩ <;> unfold adjacent <;> infer_instance

def graph (k m : ℕ) : SimpleGraph (V k m) where
  Adj := adjacent
  symm := ⟨by
    rintro (a|⟨i,a⟩) (b|⟨j,b⟩) e
    · exact e.symm
    · exact trivial
    · exact trivial
    · exact ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨by
    rintro (a|⟨i,a⟩) e
    · exact e rfl
    · exact e.2 rfl⟩

instance (k m : ℕ) : DecidableRel (graph k m).Adj := fun a b=>inferInstanceAs (Decidable (adjacent a b))

theorem connected (k m : ℕ) (hk : 0<k) : (graph k m).Connected := by
  let a : Fin k := ⟨0,hk⟩
  let r : V k m := .inl a
  letI : Nonempty (V k m) := ⟨r⟩
  have get (v : V k m) : (graph k m).Reachable r v := by
    rcases v with b|⟨i,b⟩
    · by_cases j : a=b
      · subst b
        exact .rfl
      · exact (show (graph k m).Adj r (.inl b) from j).reachable
    · exact (show (graph k m).Adj r (.inr (i,b)) from trivial).reachable
  exact ⟨fun u v=>(get u).symm.trans (get v)⟩

private theorem sum_excluding {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (a : α) (v : R) : (∑ b : α,if a≠b then v else 0)=(Fintype.card α-1) • v := by
  rw [←sum_filter,sum_const]
  have eq : (univ.filter (fun b : α=>a≠b))=univ.erase a := by ext b; simp [ne_comm]
  rw [eq,card_erase_of_mem (mem_univ _),card_univ]

theorem degree_left (k m : ℕ) (a : Fin k) : (graph k m).degree (.inl a)=k-1+2*m := by
  rw [ParametricDiamond.degree_as_sum,Fintype.sum_sum_type]
  change (∑ b : Fin k,if a≠b then (1:ℕ) else 0)+(∑ _b : Fin m×Bool,(1:ℕ))=_
  rw [sum_excluding]
  simp [Nat.mul_comm]

theorem degree_right (k m : ℕ) (i : Fin m) (a : Bool) : (graph k m).degree (.inr (i,a))=k+1 := by
  rw [ParametricDiamond.degree_as_sum,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ _b : Fin k,(1:ℕ))+(∑ j : Fin m,∑ b : Bool,if i=j ∧ a≠b then (1:ℕ) else 0)=_
  have q (j : Fin m) : (∑ b : Bool,if i=j ∧ a≠b then (1:ℕ) else 0)=if i=j then 1 else 0 := by
    by_cases e : i=j
    · subst j
      simp only [true_and,if_pos]
      rw [sum_excluding]
      simp
    · simp [e]
  simp_rw [q]
  simp

def Covers (k m : ℕ) (C : Finset (V k m)) : Prop :=
  ∀ x y,(graph k m).Adj x y→x∈C∨y∈C
noncomputable def cover (k m : ℕ) := sInf {n | ∃ C : Finset (V k m),Covers k m C ∧ C.card=n}

private def standard (k m : ℕ) : Finset (V k m) :=
  (univ.image (fun a : Fin k=>Sum.inl a)) ∪ (univ.image (fun i : Fin m=>Sum.inr (i,false)))

private theorem standard_covers (k m : ℕ) : Covers k m (standard k m) := by
  rintro (a|⟨i,a⟩) (b|⟨j,b⟩) e
  · exact Or.inl (mem_union.mpr (Or.inl (mem_image.mpr ⟨a,mem_univ _,rfl⟩)))
  · exact Or.inl (mem_union.mpr (Or.inl (mem_image.mpr ⟨a,mem_univ _,rfl⟩)))
  · exact Or.inr (mem_union.mpr (Or.inl (mem_image.mpr ⟨b,mem_univ _,rfl⟩)))
  · have sep : a≠b := e.2
    cases a <;> cases b
    · exact (sep rfl).elim
    · exact Or.inl (mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
    · exact Or.inr (mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))
    · exact (sep rfl).elim

private theorem standard_card (k m : ℕ) : (standard k m).card=k+m := by
  let A : Finset (V k m) := univ.image (fun a : Fin k=>Sum.inl a)
  let B : Finset (V k m) := univ.image (fun i : Fin m=>Sum.inr (i,false))
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v vx vy
    obtain ⟨a,_,rfl⟩ := mem_image.mp vx
    obtain ⟨b,_,eq⟩ := mem_image.mp vy
    cases eq
  change (A∪B).card=k+m
  rw [card_union_of_disjoint dis]
  dsimp [A,B]
  rw [card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ (fun a b eq=>congrArg Prod.fst (Sum.inr.inj eq))]
  simp

private theorem order (k m : ℕ) : Fintype.card (V k m)=k+2*m := by simp [Nat.mul_comm]

private theorem cover_lower (k m : ℕ) (hm : 0<m) (C : Finset (V k m)) (cover : Covers k m C) :
    k+m≤C.card := by
  by_cases all : ∀ a : Fin k,(Sum.inl a : V k m)∈C
  · have pick (i : Fin m) : ∃ b : Bool,(Sum.inr (i,b) : V k m)∈C := by
      rcases cover (.inr (i,false)) (.inr (i,true)) ⟨rfl,by decide⟩ with c|c
      · exact ⟨false,c⟩
      · exact ⟨true,c⟩
    choose b bh using pick
    let f : Fin k⊕Fin m → C
      | .inl a => ⟨.inl a,all a⟩
      | .inr i => ⟨.inr (i,b i),bh i⟩
    have inj : Function.Injective f := by
      rintro (a|a) (b|b) e
      · exact congrArg Sum.inl (Sum.inl.inj (congrArg Subtype.val e))
      · have q : (Sum.inl a : V k m)=Sum.inr (b,_) := congrArg Subtype.val e
        cases q
      · have q : (Sum.inr (a,_) : V k m)=Sum.inl b := congrArg Subtype.val e
        cases q
      · exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj (congrArg Subtype.val e)))
    have h := Fintype.card_le_of_injective f inj
    rwa [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at h
  · push Not at all
    obtain ⟨a,ha⟩ := all
    have sub : (univ.erase (Sum.inl a : V k m))⊆C := by
      rintro (b|⟨i,b⟩) hb
      · have bb : a≠b := fun e=>(mem_erase.mp hb).1 (congrArg Sum.inl e.symm)
        exact (cover (.inl a) (.inl b) bb).resolve_left ha
      · exact (cover (.inl a) (.inr (i,b)) trivial).resolve_left ha
    have l := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,order] at l
    omega

theorem cover_exact (k m : ℕ) (hm : 0<m) : cover k m=k+m := by
  let S : Set ℕ := {n | ∃ C : Finset (V k m),Covers k m C ∧ C.card=n}
  have t : k+m∈S := ⟨standard k m,standard_covers k m,standard_card k m⟩
  refine le_antisymm (Nat.sInf_le t) ?_
  obtain ⟨D,hD,h⟩ := Nat.sInf_mem (s:=S) ⟨_,t⟩
  change D.card=cover k m at h
  rw [←h]
  exact cover_lower k m hm D hD

#print axioms degree_left
#print axioms degree_right
#print axioms cover_exact
end MatchingJoin
