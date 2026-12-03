import DagEightDenseBase
import DagDegreeSignatures

open Finset DagPathSquare DagArcCount DagDegreeDeck DagSourceLayer DagTwoTails
open DagEightDense

namespace DagEightThreeSinks
set_option linter.unusedSimpArgs false

def ThreeSinks (G : Graph 8) : Prop :=
  ∃ a b c : Fin 8,a≠b ∧ a≠c ∧ b≠c ∧ outdeg G a=0 ∧ outdeg G b=0 ∧ outdeg G c=0

theorem sinks_deck {G H : Graph 8} (d : SameDeck G H) (h : ThreeSinks G) : ThreeSinks H := by
  obtain ⟨e,he⟩ := DagDegreeSignatures.full_outdegree_equiv (by decide : 4≤7) d
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := h
  exact ⟨e a,e b,e c,e.injective.ne ab,e.injective.ne ac,e.injective.ne bc,
    (he a).trans ha,(he b).trans hb,(he c).trans hc⟩

private theorem sink_edge {G : Graph 8} {i j : Fin 8} (h : outdeg G i=0) (ne : i≠j) :
    G i j=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have m : j∈univ.filter (fun v=>v≠i ∧ G i v=true) :=
    mem_filter.mpr ⟨mem_univ _,ne.symm,e⟩
  have z : (univ.filter (fun v=>v≠i ∧ G i v=true)).card=0 := h
  simp [card_eq_zero.mp z] at m

private theorem sorted {G : Graph 8} (h : ThreeSinks G) :
    ∃ a b c : Fin 8,a<b ∧ b<c ∧ outdeg G a=0 ∧ outdeg G b=0 ∧ outdeg G c=0 := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := h
  rcases lt_or_gt_of_ne ab with l1|l1 <;> rcases lt_or_gt_of_ne ac with l2|l2 <;>
    rcases lt_or_gt_of_ne bc with l3|l3
  all_goals first
    | exact ⟨a,b,c,l1,l3,ha,hb,hc⟩
    | exact ⟨a,c,b,l2,l3,ha,hc,hb⟩
    | exact ⟨b,a,c,l1,l2,hb,ha,hc⟩
    | exact ⟨b,c,a,l3,l2,hb,hc,ha⟩
    | exact ⟨c,a,b,l2,l1,hc,ha,hb⟩
    | exact ⟨c,b,a,l3,l1,hc,hb,ha⟩

def forced (a b c : Fin 8) : Finset (Fin 28) :=
  univ.filter (fun p=>(pair p).1=a ∨ (pair p).1=b ∨ (pair p).1=c)

def base0 := forced 5 6 7
def base1 := forced 4 6 7
def base2 := forced 3 6 7
def base3 := forced 4 5 7

private theorem only_patterns : ∀ a b c : Fin 8,a<b → b<c → (forced a b c).card≤5 →
    (a=5 ∧ b=6 ∧ c=7) ∨ (a=4 ∧ b=6 ∧ c=7) ∨
    (a=3 ∧ b=6 ∧ c=7) ∨ (a=4 ∧ b=5 ∧ c=7) := by decide +kernel

theorem base0_card : base0.card=3 := by decide
theorem base1_card : base1.card=4 := by decide
theorem base2_card : base2.card=5 := by decide
theorem base3_card : base3.card=5 := by decide

inductive Pattern : Finset (Fin 28) → Prop
  | last (a b : Fin 28) (ab : a<b) (ha : a∉base0) (hb : b∉base0) :
      Pattern (insert a (insert b base0))
  | middle (a : Fin 28) (ha : a∉base1) : Pattern (insert a base1)
  | early : Pattern base2
  | gap : Pattern base3

theorem pattern_of_graph {G : Graph 8} (fg : Forward G) (cnt : arcCount G univ=23)
    (sink : ThreeSinks G) : Pattern (missing G) := by
  let S := missing G
  change Pattern S
  have e : S.card=5 := by have q := arcCount_complement G fg; change (missing G).card=5; omega
  obtain ⟨a,b,c,ab,bc,ha,hb,hc⟩ := sorted sink
  have sub : forced a b c⊆S := by
    intro p hp
    have r := (mem_filter.mp hp).2
    have ne := (pair_lt p).ne
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases r with r|r|r
    · exact sink_edge (r.symm ▸ ha) ne
    · exact sink_edge (r.symm ▸ hb) ne
    · exact sink_edge (r.symm ▸ hc) ne
  have le : (forced a b c).card≤5 := e ▸ card_le_card sub
  rcases only_patterns a b c ab bc le with h|h|h|h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    change base0⊆S at sub
    have rest : (S\base0).card=2 := by rw [card_sdiff_of_subset sub,e,base0_card]
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp rest
    have xs : x∈S\base0 := eq ▸ mem_insert_self _ _
    have ys : y∈S\base0 := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have union : (S\base0)∪base0=S := sdiff_union_of_subset sub
    rw [eq,insert_union,singleton_union] at union
    rcases lt_or_gt_of_ne ne with xy|yx
    · exact union ▸ Pattern.last x y xy (mem_sdiff.mp xs).2 (mem_sdiff.mp ys).2
    · rw [insert_comm] at union
      exact union ▸ Pattern.last y x yx (mem_sdiff.mp ys).2 (mem_sdiff.mp xs).2
  · obtain ⟨rfl,rfl,rfl⟩ := h
    change base1⊆S at sub
    have rest : (S\base1).card=1 := by rw [card_sdiff_of_subset sub,e,base1_card]
    obtain ⟨x,eq⟩ := card_eq_one.mp rest
    have xs : x∈S\base1 := eq ▸ mem_singleton_self _
    have union : (S\base1)∪base1=S := sdiff_union_of_subset sub
    rw [eq,singleton_union] at union
    exact union ▸ Pattern.middle x (mem_sdiff.mp xs).2
  · obtain ⟨rfl,rfl,rfl⟩ := h
    have eq : base2=S := eq_of_subset_of_card_le sub (by rw [e,base2_card])
    exact eq ▸ Pattern.early
  · obtain ⟨rfl,rfl,rfl⟩ := h
    have eq : base3=S := eq_of_subset_of_card_le sub (by rw [e,base3_card])
    exact eq ▸ Pattern.gap

def label (i j : Fin 8) : Fin 28 := ⟨index i j%28,by omega⟩
def fromMissing (S : Finset (Fin 28)) : Graph 8 :=
  fun i j=>decide (i<j ∧ label i j∉S)

theorem fromMissing_eq {G : Graph 8} (fg : Forward G) : fromMissing (missing G)=G := by
  funext i j
  by_cases e : i<j
  · obtain ⟨p,hp⟩ := pair_ex i j e
    have ix := pair_index p
    rw [hp] at ix
    have eq : label i j=p := Fin.ext (by unfold label; dsimp; rw [ix,Nat.mod_eq_of_lt p.isLt])
    cases v : G i j <;> simp [fromMissing,e,eq,missing,hp,v]
  · have no : G i j=false := Bool.eq_false_iff.mpr (fun x=>e (fg i j x))
    simp [fromMissing,e,no]

#print axioms pattern_of_graph
end DagEightThreeSinks
