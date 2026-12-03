import ClawFreeDiamondWitness
import Mathlib.Tactic.FinCases

namespace ClawFreeDiamondWitness
open Finset SimpleGraph
set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

private def zone (v : V) : Fin 3 := if v.val≤6 then 0 else if v.val≤14 then 1 else 2
private def within (v : V) : Fin 3 :=
  ⟨if v.val≤6 then ([1,1,1,2,0,0,0]:List ℕ)[v.val]!
    else if v.val≤14 then ([0,0,0,1,1,2,2,2]:List ℕ)[v.val-7]!
    else ([1,1,1,2,0,0,0]:List ℕ)[21-v.val]!,by
    have b : ∀ x : V,(if x.val≤6 then ([1,1,1,2,0,0,0]:List ℕ)[x.val]!
      else if x.val≤14 then ([0,0,0,1,1,2,2,2]:List ℕ)[x.val-7]!
      else ([1,1,1,2,0,0,0]:List ℕ)[21-x.val]!)<3 := by decide +kernel
    exact b v⟩

private theorem color_cover : ∀ x y : V,x≠y → zone x=zone y → within x=within y → graph.Adj x y :=
  by decide +kernel

private theorem left_triples : ∀ x y z : V, x≠y → x≠z → y≠z →
    zone x=0 → zone y=0 → zone z=0 →
    ¬graph.Adj x y → ¬graph.Adj x z → ¬graph.Adj y z → x=6 ∨ y=6 ∨ z=6 := by decide +kernel

private theorem right_triples : ∀ x y z : V, x≠y → x≠z → y≠z →
    zone x=2 → zone y=2 → zone z=2 →
    ¬graph.Adj x y → ¬graph.Adj x z → ¬graph.Adj y z → x=15 ∨ y=15 ∨ z=15 := by decide +kernel

private def middle_code (v : V) : Fin 2 := if v.val≤10 then 0 else 1

private theorem middle_two : ∀ x y : V,x≠y → zone x=1 → zone y=1 →
    x≠7 → x≠14 → y≠7 → y≠14 → middle_code x=middle_code y → graph.Adj x y :=
  by decide +kernel

private theorem count_injective {U : Finset V} {n : ℕ} (f : V→Fin n)
    (sep : ∀ x∈U,∀ y∈U,x≠y → f x≠f y) : U.card≤n := by
  let g (x : U) := f x.val
  have inj : Function.Injective g := by
    intro x y e
    apply Subtype.ext
    by_contra ne
    exact sep _ x.prop _ y.prop ne e
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective g inj

private theorem independent_bound (S : Finset V) (ind : graph.IsIndepSet (S : Set V)) :
    S.card≤8 := by
  let L := S.filter (fun x=>zone x=0)
  let M := S.filter (fun x=>zone x=1)
  let R := S.filter (fun x=>zone x=2)
  have cap (k : Fin 3) : (S.filter (fun x=>zone x=k)).card≤3 := by
    apply count_injective within
    intro x hx y hy ne eq
    obtain ⟨xs,xc⟩ := mem_filter.mp hx
    obtain ⟨ys,yc⟩ := mem_filter.mp hy
    exact ind xs ys ne (color_cover x y ne (xc.trans yc.symm) eq)
  have l3 : L.card≤3 := cap 0
  have m3 : M.card≤3 := cap 1
  have r3 : R.card≤3 := cap 2
  have eq : L∪M∪R=S := by
    ext x
    by_cases s : x∈S
    · have c : zone x=0 ∨ zone x=1 ∨ zone x=2 := by
        generalize zone x=k
        fin_cases k <;> decide
      simpa [L,M,R,s,or_assoc] using c
    · simp [L,M,R,s]
  have lm : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro v a b
    have h := (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
    exact (by decide : (0:Fin 3)≠1) h
  have lr : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro v a b
    have h := (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
    exact (by decide : (0:Fin 3)≠2) h
  have mr : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro v a b
    have h := (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2
    exact (by decide : (1:Fin 3)≠2) h
  have size : L.card+M.card+R.card=S.card := by
    rw [←card_union_of_disjoint lm,←card_union_of_disjoint (disjoint_union_left.mpr ⟨lr,mr⟩),eq]
  by_cases a : (6:V)∈S
  · by_cases b : (15:V)∈S
    · have m2 : M.card≤2 := by
        apply count_injective middle_code
        intro x hx y hy ne h
        obtain ⟨xs,xc⟩ := mem_filter.mp hx
        obtain ⟨ys,yc⟩ := mem_filter.mp hy
        have left (z : V) (zs : z∈S) : z≠7 := by
          intro e
          subst z
          exact ind a zs (by decide) (by decide +kernel)
        have right (z : V) (zs : z∈S) : z≠14 := by
          intro e
          subst z
          exact ind zs b (by decide) (by decide +kernel)
        exact ind xs ys ne (middle_two x y ne xc yc (left x xs) (right x xs)
          (left y ys) (right y ys) h)
      omega
    · have r2 : R.card≤2 := by
        by_contra! k
        obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp k
        obtain ⟨xs,xc⟩ := mem_filter.mp hx
        obtain ⟨ys,yc⟩ := mem_filter.mp hy
        obtain ⟨zs,zc⟩ := mem_filter.mp hz
        rcases right_triples x y z xy xz yz xc yc zc (ind xs ys xy) (ind xs zs xz) (ind ys zs yz)
          with rfl|rfl|rfl
        · exact b xs
        · exact b ys
        · exact b zs
      omega
  · have l2 : L.card≤2 := by
      by_contra! k
      obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp k
      obtain ⟨xs,xc⟩ := mem_filter.mp hx
      obtain ⟨ys,yc⟩ := mem_filter.mp hy
      obtain ⟨zs,zc⟩ := mem_filter.mp hz
      rcases left_triples x y z xy xz yz xc yc zc (ind xs ys xy) (ind xs zs xz) (ind ys zs yz)
        with rfl|rfl|rfl
      · exact a xs
      · exact a ys
      · exact a zs
    omega

theorem indep_eq_eight : graph.indepNum=8 := by
  obtain ⟨A,hA⟩ := graph.exists_isNIndepSet_indepNum
  have cap := independent_bound A hA.isIndepSet
  rw [hA.card_eq] at cap
  let S : Finset V := {13,10,7,15,18,19,5,2}
  have I : ∀ x y : V,x∈S → y∈S → x≠y → ¬graph.Adj x y := by decide +kernel
  have h : graph.IsIndepSet (S : Set V) := fun _ hx _ hy h=>I _ _ hx hy h
  have le := h.card_le_indepNum
  have size : S.card=8 := by decide +kernel
  rw [size] at le
  exact le_antisymm cap le

#print axioms indep_eq_eight
end ClawFreeDiamondWitness
