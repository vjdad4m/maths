import CardinalityLocalModuleRelabel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def threeIncidence (T : Fin 3→Finset V) (x : V) : ℕ :=
  (if x∈T 0 then 1 else 0)+(if x∈T 1 then 2 else 0)+(if x∈T 2 then 4 else 0)

def threeSupport (T : Fin 3→Finset V) : Finset V :=
  (univ:Finset (Fin 3)).biUnion T

def threeRegion (T : Fin 3→Finset V) (j : Fin 7) : Finset V :=
  (threeSupport T).filter (fun x => threeIncidence T x=j.val+1)

def threeRegionCount (T : Fin 3→Finset V) (j : Fin 7) : ℕ := (threeRegion T j).card

theorem three_incidence_bit (T : Fin 3→Finset V) (x : V) (i : Fin 3) :
    (threeIncidence T x).testBit i.val = decide (x∈T i) := by
  by_cases a : x∈T 0 <;> by_cases b : x∈T 1 <;> by_cases c : x∈T 2 <;>
    fin_cases i <;> simp [threeIncidence,a,b,c] <;> decide

theorem three_incidence_bounds (T : Fin 3→Finset V) (x : V) (xT : x∈threeSupport T) :
    0<threeIncidence T x ∧ threeIncidence T x<8 := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp xT
  by_cases a : x∈T 0 <;> by_cases b : x∈T 1 <;> by_cases c : x∈T 2 <;>
    simp [threeIncidence,a,b,c]
  fin_cases i <;> contradiction

theorem threeRegion_exists (T : Fin 3→Finset V) (x : V) (xT : x∈threeSupport T) :
    ∃ j : Fin 7, x∈threeRegion T j := by
  obtain ⟨lo,hi⟩ := three_incidence_bounds T x xT
  let j : Fin 7 := ⟨threeIncidence T x-1,by omega⟩
  have hj : threeIncidence T x=j.val+1 := by dsimp [j]; omega
  exact ⟨j,mem_filter.mpr ⟨xT,hj⟩⟩

theorem threeRegion_member_bit (T : Fin 3→Finset V) (j : Fin 7) (i : Fin 3)
    {x : V} (h : x∈threeRegion T j) :
    x∈T i ↔ (j.val+1).testBit i.val = true := by
  have q := three_incidence_bit T x i
  rw [(mem_filter.mp h).2] at q
  exact (decide_eq_true_iff.symm.trans (congrArg (fun a : Bool => a=true) q.symm).to_iff)

theorem threeRegion_disjoint (T : Fin 3→Finset V) (j k : Fin 7) (ne : j≠k) :
    Disjoint (threeRegion T j) (threeRegion T k) := by
  apply disjoint_left.mpr
  intro x a b
  have e := (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
  exact ne (Fin.ext (by omega))

theorem threeRegion_root_card (T : Fin 3→Finset V) (i : Fin 3) :
    (T i).card =
      ∑ j∈(univ:Finset (Fin 7)).filter (fun j => (j.val+1).testBit i.val),threeRegionCount T j := by
  classical
  let U := (univ:Finset (Fin 7)).filter (fun j => (j.val+1).testBit i.val)
  have eql : U.biUnion (threeRegion T)=T i := by
    ext x
    constructor
    · intro h
      obtain ⟨j,jU,xj⟩ := mem_biUnion.mp h
      exact (threeRegion_member_bit T j i xj).mpr (mem_filter.mp jU).2
    · intro h
      have used : x∈threeSupport T := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
      obtain ⟨j,jx⟩ := threeRegion_exists T x used
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(threeRegion_member_bit T j i jx).mp h⟩,jx⟩
  rw [←eql,card_biUnion (fun j _ k _ n => threeRegion_disjoint T j k n)]
  rfl

/-- Matching the seven intersection-region sizes is enough to relabel
a finite three-generator model inside an arbitrary ambient type. -/
theorem three_relabel_of_region_counts
    {n : ℕ} (S : Fin 3→Finset (Fin n)) (T : Fin 3→Finset V)
    (all : ∀ x : Fin n,x∈threeSupport S)
    (counts : ∀ j : Fin 7,threeRegionCount S j=threeRegionCount T j) :
    ∃ f : Fin n ↪ V,∀ i : Fin 3,(S i).map f=T i := by
  classical
  let rel (j : Fin 7) : ↥(threeRegion S j) ≃ ↥(threeRegion T j) :=
    Fintype.equivOfCardEq (by simpa [threeRegionCount,Fintype.card_coe] using counts j)
  let choose (x : Fin n) : Fin 7 := Classical.choose (threeRegion_exists S x (all x))
  have inChoose (x : Fin n) : x∈threeRegion S (choose x) :=
    Classical.choose_spec (threeRegion_exists S x (all x))
  let lift (x : Fin n) : V := (rel (choose x) ⟨x,inChoose x⟩).val
  have fit (x : Fin n) : lift x∈threeRegion T (choose x) :=
    (rel (choose x) ⟨x,inChoose x⟩).property
  have unique (x : Fin n) (j : Fin 7) (h : x∈threeRegion S j) : choose x=j :=
    Fin.ext (by
      have p := (mem_filter.mp (inChoose x)).2
      have q := (mem_filter.mp h).2
      omega)
  have formula (x : Fin n) (j : Fin 7) (h : x∈threeRegion S j) :
      lift x=(rel j ⟨x,h⟩).val := by
    have e := unique x j h
    subst j
    rfl
  have inject : Function.Injective lift := by
    intro x y he
    have same : choose x=choose y := Fin.ext (by
      have xx := (mem_filter.mp (fit x)).2
      have yy := (mem_filter.mp (fit y)).2
      rw [he] at xx
      omega)
    have yj : y∈threeRegion S (choose x) := same.symm ▸ inChoose y
    have xx := formula x (choose x) (inChoose x)
    have yy := formula y (choose x) yj
    have e : rel (choose x) ⟨x,inChoose x⟩=rel (choose x) ⟨y,yj⟩ :=
      Subtype.ext (xx.symm.trans (he.trans yy))
    exact congrArg Subtype.val ((rel (choose x)).injective e)
  let f : Fin n↪V := ⟨lift,inject⟩
  refine ⟨f,?_⟩
  intro i
  ext y
  constructor
  · intro yh
    obtain ⟨x,xi,rfl⟩ := mem_map.mp yh
    exact (threeRegion_member_bit T (choose x) i (fit x)).mpr
      ((threeRegion_member_bit S (choose x) i (inChoose x)).mp xi)
  · intro yh
    have used : y∈threeSupport T := mem_biUnion.mpr ⟨i,mem_univ _,yh⟩
    obtain ⟨j,jy⟩ := threeRegion_exists T y used
    let x := (rel j).symm ⟨y,jy⟩
    have xm : x.val∈S i := (threeRegion_member_bit S j i x.property).mpr
      ((threeRegion_member_bit T j i jy).mp yh)
    refine mem_map.mpr ⟨x.val,xm,?_⟩
    change lift x.val=y
    rw [formula x.val j x.property]
    exact congrArg Subtype.val ((rel j).apply_symm_apply ⟨y,jy⟩)

#print axioms three_relabel_of_region_counts
end UnionClosedBoundary
