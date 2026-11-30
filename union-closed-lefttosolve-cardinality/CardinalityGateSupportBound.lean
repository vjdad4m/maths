import CardinalityPairGateBudget
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Two active gates are enough even with many other shared points,
provided the anchor pays for all possible one-gate trace patterns. -/
theorem cardinalityWeighted_gate_support_bound
    (F : Finset (Finset V)) (T Gates : Finset V) (x y : V) (xy : x≠y)
    (xt : x∈T) (yt : y∈T) (tF : T∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hits : ∀ A∈F,(A∩T).Nonempty → x∈A ∨ y∈A)
    (allTraces : ∀ A∈F, A∩T⊆Gates ∨ T⊆A)
    (budget : 2^((Gates\({x,y}:Finset V)).card)+1≤T.card) :
    ∃ z∈({x,y}:Finset V),0≤score F z := by
  classical
  apply cardinalityWeighted_pair_gate_budget F T x y xy xt yt tF cl hits
  intro R r
  let H := pointTraceFamily F T R
  let L := H.filter (singleGateTrace x y)
  let P : Finset V := {x,y}
  let C := Gates\P
  let box := (univ:Finset Bool) ×ˢ C.powerset
  let code (A : Finset V) : Bool × Finset V := (decide (x∈A),A\P)
  have sub (A : Finset V) (a : A∈L) : A⊆Gates := by
    obtain ⟨aH,one⟩ := mem_filter.mp a
    obtain ⟨B,b,e⟩ := mem_image.mp aH
    have bF := (mem_filter.mp b).1
    have notTop : ¬T⊆B := by
      intro h
      have xx : x∈A := e ▸ mem_inter.mpr ⟨h xt,xt⟩
      have yy : y∈A := e ▸ mem_inter.mpr ⟨h yt,yt⟩
      exact one.elim (fun a => a.2 yy) (fun a => a.2 xx)
    exact e ▸ (allTraces B bF).resolve_right notTop
  have path : ∀ A∈L, code A∈box := by
    intro A a
    refine mem_product.mpr ⟨mem_univ _,mem_powerset.mpr ?_⟩
    intro p pp
    obtain ⟨m,no⟩ := mem_sdiff.mp pp
    exact mem_sdiff.mpr ⟨sub A a m,no⟩
  have inject : Set.InjOn code (↑L : Set (Finset V)) := by
    intro A a B b eq
    have f : (decide (x∈A):Bool)=decide (x∈B) := congrArg Prod.fst eq
    have t : A\P=B\P := congrArg Prod.snd eq
    have xx : x∈A ↔ x∈B := by
      by_cases aa : x∈A <;> by_cases bb : x∈B <;> simp_all
    have opposite (S : Finset V) (h : S∈L) : y∈S ↔ x∉S := by
      obtain ⟨_,gate⟩ := mem_filter.mp h
      rcases gate with h|h
      · exact iff_of_false h.2 (not_not_intro h.1)
      · exact iff_of_true h.1 h.2
    ext z
    by_cases zx : z=x
    · exact zx.symm ▸ xx
    by_cases zy : z=y
    · subst z
      exact (opposite A a).trans (xx.not.trans (opposite B b).symm)
    have zn : z∉P := by simp [P,zx,zy]
    have membership : z∈A\P ↔ z∈B\P := by rw [t]
    simpa only [mem_sdiff,zn,not_false_eq_true,and_true] using membership
  have bcard : box.card = 2*2^C.card := by
    unfold box
    rw [card_product,card_powerset]
    simp
  have n : L.card≤box.card :=
    card_le_card_of_injOn code path inject
  rw [bcard] at n
  change 2^C.card+1≤T.card at budget
  change L.card+2≤2*T.card
  omega

/-- Three arbitrary gates are allowed even when the third one is
untied, provided it never forms a nonempty trace by itself. -/
theorem cardinalityWeighted_three_gates_no_lone_third
    (F : Finset (Finset V)) (T : Finset V) (x y z : V)
    (xy : x≠y) (zx : z≠x) (zy : z≠y)
    (xt : x∈T) (yt : y∈T) (zt : z∈T) (tF : T∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (allTraces : ∀ A∈F, A∩T⊆({x,y,z}:Finset V) ∨ T⊆A)
    (notLoneThird : ∀ A∈F, A∩T≠{z}) :
    ∃ w∈({x,y}:Finset V),0≤score F w := by
  classical
  refine cardinalityWeighted_gate_support_bound F T {x,y,z} x y xy xt yt tF cl ?_ allTraces ?_
  · intro A aF aN
    rcases allTraces A aF with cut|full
    · by_contra! h
      apply notLoneThird A aF
      have each : A∩T⊆({z}:Finset V) := by
        intro a ha
        have m := cut ha
        simp only [mem_insert,mem_singleton] at m ⊢
        rcases m with r|r|r
        · exact False.elim (h.1 (r ▸ (mem_inter.mp ha).1))
        · exact False.elim (h.2 (r ▸ (mem_inter.mp ha).1))
        · exact r
      obtain ⟨a,ha⟩ := aN
      have az := mem_singleton.mp (each ha)
      exact Subset.antisymm each (singleton_subset_iff.mpr (az ▸ ha))
    · exact Or.inl (full xt)
  · have rest : ({x,y,z}:Finset V)\{x,y}={z} := by
      ext w
      simp only [mem_sdiff,mem_insert,mem_singleton]
      constructor
      · rintro ⟨e,h⟩
        tauto
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl),not_or.mpr ⟨zx,zy⟩⟩
    rw [rest,card_singleton]
    have bound : ({x,y,z}:Finset V).card≤T.card :=
      card_le_card (by
        intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl|rfl <;> assumption)
    have three : ({x,y,z}:Finset V).card=3 := by
      simp [card_insert_of_notMem,xy,Ne.symm zy,Ne.symm zx]
    omega

#print axioms cardinalityWeighted_gate_support_bound
#print axioms cardinalityWeighted_three_gates_no_lone_third
end UnionClosedBoundary
