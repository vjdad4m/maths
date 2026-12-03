import TriangleFreeTriameterIndep
import PathRadius

namespace IndependentRadialPacking
open SimpleGraph Finset
open private walk_moves from PathRadius

private instance : DecidableRel (pathGraph 4).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

private abbrev P := pathGraph 4

private theorem tri : ∀ x y z : Fin 4,P.Adj x y → P.Adj x z → ¬P.Adj y z :=
  by decide +kernel

private def code (v : Fin 4) : Fin 2 := ⟨v.val/2,by have h := v.isLt; omega⟩
private theorem code_covers : ∀ x y : Fin 4,x≠y → code x=code y → P.Adj x y :=
  by decide +kernel

theorem path_four_indep : P.indepNum=2 := by
  obtain ⟨S,s⟩ := P.exists_isNIndepSet_indepNum
  let f (v : S) : Fin 2 := code v.val
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    by_contra ne
    exact s.isIndepSet a.prop b.prop ne (code_covers _ _ ne e)
  have sz := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fin,s.card_eq] at sz
  let A : Finset (Fin 4) := {0,2}
  have I : ∀ x y : Fin 4,x∈A → y∈A → x≠y → ¬P.Adj x y := by decide +kernel
  have h : P.IsIndepSet (A : Set (Fin 4)) := fun _ x _ y h=>I _ _ x y h
  have low := h.card_le_indepNum
  have c : A.card=2 := by decide +kernel
  rw [c] at low
  exact le_antisymm sz low

private theorem distance_lower (a b : Fin 4) : b.val-a.val≤P.dist a b := by
  obtain ⟨p,len⟩ := (pathGraph_connected 3 a b).exists_walk_length_eq_dist
  have h := walk_moves p
  rw [len] at h
  change b.val≤a.val+P.dist a b at h
  omega

theorem path_four_sharp : TriangleFreeTriameter.triameter P=6 := by
  have up := triangle_free_triameter_bound P (pathGraph_connected 3) tri
  rw [path_four_indep] at up
  have z := TriangleFreeTriameter.le_triameter P
    (a:=(0:Fin 4)) (b:=(1:Fin 4)) (c:=(3:Fin 4)) (by decide) (by decide) (by decide)
  have a : 1≤P.dist (0:Fin 4) 1 := distance_lower 0 1
  have b : 2≤P.dist (1:Fin 4) 3 := distance_lower 1 3
  have c : 3≤P.dist (0:Fin 4) 3 := distance_lower 0 3
  omega

#print axioms path_four_sharp
end IndependentRadialPacking
