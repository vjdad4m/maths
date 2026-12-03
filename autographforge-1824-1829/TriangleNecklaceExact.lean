import TriangleNecklace
import Mathlib.Tactic.Linarith

namespace TriangleNecklace
open Finset SimpleGraph CompleteCycle ClawFreeTree
set_option maxHeartbeats 14000000

private theorem base_card (k : ℕ) : Fintype.card (B k)=2*(k+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
private theorem order (k : ℕ) : Fintype.card (V k)=6*(k+1) := by
  rw [Fintype.card_prod,base_card,Fintype.card_fin]
  omega

private def select (k : ℕ) : B k↪V k :=
  ⟨fun p=>(p,0),fun _ _ eq=>congrArg Prod.fst eq⟩
private def totalSet (k : ℕ) : Finset (V k) := univ.map (select k)
private theorem in_total {k : ℕ} (x : V k) :
    x∈totalSet k ↔ x.2=0 := by
  constructor
  · intro h
    obtain ⟨p,_,eq⟩ := mem_map.mp h
    exact (congrArg (fun z : V k=>z.2) eq).symm
  · intro h
    exact mem_map.mpr ⟨x.1,mem_univ _,Prod.ext rfl h.symm⟩

theorem total_exact (k : ℕ) : totalNumber (G k)=2*(k+1) := by
  let S := totalSet k
  have h : TotalDominates (G k) S := by
    intro x
    by_cases h0 : x.2=0
    · exact ⟨cross x,(in_total (cross x)).mpr ((cross_port x).trans h0),across x⟩
    · refine ⟨(x.1,0),(in_total (x.1,0)).mpr rfl,⟨?_,Or.inl rfl⟩⟩
      exact fun e=>h0 (congrArg Prod.snd e)
  have card : S.card=2*(k+1) := by
    change (univ.map (select k)).card=2*(k+1)
    rw [card_map,card_univ,base_card]
  let A : Set ℕ := {n | ∃ S : Finset (V k),TotalDominates (G k) S ∧ S.card=n}
  have good : 2*(k+1)∈A := ⟨S,h,card⟩
  apply le_antisymm (Nat.sInf_le good)
  obtain ⟨T,hT,t⟩ := Nat.sInf_mem (show A.Nonempty from ⟨_,good⟩)
  change T.card=totalNumber (G k) at t
  have sub : (univ : Finset (V k))⊆T.biUnion (fun v=>(G k).neighborFinset v) := by
    intro x _
    obtain ⟨u,um,adj⟩ := hT x
    exact mem_biUnion.mpr ⟨u,um,((G k).mem_neighborFinset u x).mpr adj.symm⟩
  have bd := (card_le_card sub).trans
    (card_biUnion_le (s:=T) (t:=fun v=>(G k).neighborFinset v))
  simp_rw [card_neighborFinset_eq_degree,cubic,card_univ,order,sum_const,Nat.nsmul_eq_mul,t] at bd
  change 2*(k+1)≤totalNumber (G k)
  omega

private def omittedPort (b : Bool) : Fin 3 := if b then 2 else 1
private theorem omit_sep : ∀ b : Bool,omittedPort b≠omittedPort (!b) := by decide +kernel
private def omittedMap (k : ℕ) : B k↪V k :=
  ⟨fun p=>(p,omittedPort p.2),fun _ _ eq=>congrArg Prod.fst eq⟩
private def omitted (k : ℕ) : Finset (V k) := univ.map (omittedMap k)
private def coversSet (k : ℕ) : Finset (V k) := univ \ omitted k

private theorem omit_port {k : ℕ} {x : V k} (h : x∈omitted k) :
    x.2=omittedPort x.1.2 := by
  obtain ⟨p,_,eq⟩ := mem_map.mp h
  rw [←eq]
  rfl

theorem cover_exact (k : ℕ) : coverNumber (G k)=4*(k+1) := by
  let U := coversSet k
  have cov : Covers (G k) U := by
    intro a b e
    by_contra! bad
    have aa : a∈omitted k := by
      by_contra h
      exact bad.1 (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    have bb : b∈omitted k := by
      by_contra h
      exact bad.2 (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    have ap := omit_port aa
    have bp := omit_port bb
    rcases e with ⟨ne,same|eq⟩
    · exact ne (Prod.ext same (ap.trans (by rw [same,←bp])))
    · rw [←eq,cross_port,cross_side,ap] at bp
      exact omit_sep a.1.2 bp
  have cnt := card_sdiff_add_card_eq_card (subset_univ (omitted k))
  rw [omitted,card_map,card_univ,card_univ,order,base_card] at cnt
  have cnt' : U.card+2*(k+1)=6*(k+1) := by
    change U.card+2*(k+1)=6*(k+1) at cnt
    exact cnt
  have upper : U.card=4*(k+1) := by omega
  let A : Set ℕ := {n | ∃ S : Finset (V k),Covers (G k) S ∧ S.card=n}
  have good : 4*(k+1)∈A := ⟨U,cov,upper⟩
  apply le_antisymm (Nat.sInf_le good)
  obtain ⟨S,hS,s⟩ := Nat.sInf_mem (show A.Nonempty from ⟨_,good⟩)
  change S.card=coverNumber (G k) at s
  let W := (univ : Finset (V k)) \ S
  let f (v : W) : B k := v.val.1
  have inject : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    by_contra ne
    rcases hS _ _ ⟨ne,Or.inl eq⟩ with x|y
    · exact (mem_sdiff.mp a.prop).2 x
    · exact (mem_sdiff.mp b.prop).2 y
  have w := Fintype.card_le_of_injective f inject
  rw [Fintype.card_coe,base_card] at w
  have c := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ,order] at c
  change W.card+S.card=6*(k+1) at c
  change 4*(k+1)≤coverNumber (G k)
  omega

theorem refutes_any_slope_below_two (a b extra : ℕ) (sl : a<2*b) :
    ∃ k,(G k).Connected ∧ (G k).CliqueFree 4 ∧ (∀ v,(G k).degree v=3) ∧
      a*totalNumber (G k)+extra<b*coverNumber (G k) := by
  let k := extra+1
  refine ⟨k,connected k,k4_free k,cubic,?_⟩
  rw [total_exact,cover_exact]
  have q := Nat.mul_le_mul_right (k+1) (show 2*a+1≤4*b by omega)
  have e : k=extra+1 := rfl
  nlinarith

#print axioms refutes_any_slope_below_two
end TriangleNecklace
