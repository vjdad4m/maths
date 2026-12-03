import DagKelly
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Finset SimpleGraph
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagKelly

namespace DagKelly
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

def weakSimple (G : V→V→Bool) : SimpleGraph V where
  Adj a b := a≠b ∧ (G a b=true ∨ G b a=true)
  symm := ⟨by intro a b h; exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

def WeakConnected (G : V→V→Bool) (S : Finset V) : Prop :=
  ((weakSimple G).induce (↑S : Set V)).Connected

theorem copy_connected_iff {P : Graph m} {G : V→V→Bool} {S : Finset V}
    (c : Copy P G S) : (weakSimple P).Connected ↔ WeakConnected G S := by
  obtain ⟨e,h⟩ := c
  have map (a b : Fin m) : ((weakSimple G).induce (↑S : Set V)).Adj (e a) (e b) ↔
      (weakSimple P).Adj a b := by
    change (↑(e a) : V)≠e b ∧ (G (e a) (e b)=true ∨ G (e b) (e a)=true) ↔
      a≠b ∧ (P a b=true ∨ P b a=true)
    rw [←h a b,←h b a,ne_eq,Subtype.coe_inj,e.injective.eq_iff]
  let iso : weakSimple P ≃g (weakSimple G).induce (↑S : Set V) := ⟨e,fun {a b}=>map a b⟩
  exact iso.connected_iff

noncomputable def indexEquiv (S : Finset V) : Fin S.card≃S :=
  Fintype.equivOfCardEq (by simp)

noncomputable def inducedPattern (G : V→V→Bool) (S : Finset V) : Graph S.card :=
  fun i j=>G (indexEquiv S i) (indexEquiv S j)

theorem induced_copy (G : V→V→Bool) (S : Finset V) : Copy (inducedPattern G S) G S :=
  ⟨indexEquiv S,fun _ _=>rfl⟩

theorem induced_pattern_connected {G : V→V→Bool} {S : Finset V} (h : WeakConnected G S) :
    (weakSimple (inducedPattern G S)).Connected :=
  (copy_connected_iff (induced_copy G S)).mpr h

theorem singleton_connected (G : V→V→Bool) (a : V) : WeakConnected G {a} := by
  let a' : (↑({a} : Finset V) : Set V) := ⟨a,mem_singleton_self _⟩
  let _ : Nonempty (↑({a} : Finset V) : Set V) := ⟨a'⟩
  refine ⟨fun x y=>?_⟩
  have e : x=y := Subtype.ext ((mem_singleton.mp x.prop).trans (mem_singleton.mp y.prop).symm)
  exact e ▸ Reachable.refl x

theorem extend_connected {G : V→V→Bool} {S : Finset V} {a b : V}
    (conn : WeakConnected G S) (bm : b∈S) (arc : (weakSimple G).Adj b a) :
    WeakConnected G (insert a S) := by
  let T := insert a S
  let GS := (weakSimple G).induce (↑S : Set V)
  let GT := (weakSimple G).induce (↑T : Set V)
  let sf : GS →g GT := ⟨fun x=>⟨x.val,mem_insert_of_mem x.prop⟩,fun h=>h⟩
  let r : (↑S : Set V) := ⟨b,bm⟩
  let a' : (↑T : Set V) := ⟨a,mem_insert_self _ _⟩
  let _ : Nonempty (↑T : Set V) := ⟨a'⟩
  have reach (v : (↑T : Set V)) : GT.Reachable (sf r) v := by
    have vm : v.val=a ∨ v.val∈S := mem_insert.mp v.prop
    obtain e|e := vm
    · have id : v=a' := Subtype.ext e
      rw [id]
      exact Adj.reachable arc
    · have id : v=sf (⟨v.val,e⟩ : (↑S : Set V)) := rfl
      rw [id]
      exact (conn.preconnected r ⟨v.val,e⟩).map sf
  exact ⟨fun v w=>(reach v).symm.trans (reach w)⟩

def NoCross (G : V→V→Bool) (S C : Finset V) : Prop :=
  ∀ a∈C,∀ b∈S\C,G a b=false ∧ G b a=false

theorem noCross_maximal {G : V→V→Bool} {S C : Finset V}
    (cs : C⊆S) (conn : WeakConnected G C)
    (max : ∀ D⊆S,WeakConnected G D → D.card≤C.card) :
    NoCross G S C := by
  intro a ha b hb
  have sep := mem_sdiff.mp hb
  have n : a≠b := fun z=>sep.2 (z ▸ ha)
  have no : ¬(weakSimple G).Adj a b := by
    intro adj
    have sub : insert b C⊆S := insert_subset_iff.mpr ⟨sep.1,cs⟩
    have size := max _ sub (extend_connected conn ha adj)
    rw [card_insert_of_notMem sep.2] at size
    omega
  exact ⟨Bool.eq_false_iff.mpr (fun h=>no ⟨n,Or.inl h⟩),
    Bool.eq_false_iff.mpr (fun h=>no ⟨n,Or.inr h⟩)⟩

theorem connected_subset_side {G : V→V→Bool} {S C U : Finset V}
    (uS : U⊆S) (sep : NoCross G S C) (conn : WeakConnected G U) :
    U⊆C ∨ U⊆S\C := by
  by_cases some : ∃ a∈U,a∈C
  · obtain ⟨a,au,ac⟩ := some
    left
    intro b bu
    let p : (↑U : Set V) := ⟨a,au⟩
    let q : (↑U : Set V) := ⟨b,bu⟩
    have r := (reachable_iff_reflTransGen p q).mp (conn.preconnected p q)
    have closed {x y : (↑U : Set V)} (e : ((weakSimple G).induce (↑U : Set V)).Adj x y)
        (hx : x.val∈C) : y.val∈C := by
      by_contra z
      have t := sep x.val hx y.val (mem_sdiff.mpr ⟨uS y.prop,z⟩)
      have h : (weakSimple G).Adj x.val y.val := e
      change x.val≠y.val ∧ (G x.val y.val=true ∨ G y.val x.val=true) at h
      rw [t.1,t.2] at h
      exact h.2.elim Bool.false_ne_true Bool.false_ne_true
    have pa : p.val∈C := ac
    have go {z : (↑U : Set V)}
        (w : Relation.ReflTransGen ((weakSimple G).induce (↑U : Set V)).Adj p z) :
        z.val∈C := by
      induction w with
      | refl => exact pa
      | tail _ e ih => exact closed e ih
    exact go r
  · right
    intro b bu
    exact mem_sdiff.mpr ⟨uS bu,fun bc=>some ⟨b,bu,bc⟩⟩

theorem occurrences_split {P : Graph m} {G : V→V→Bool} {S C : Finset V}
    (pc : (weakSimple P).Connected) (cs : C⊆S) (sep : NoCross G S C) :
    occurrences P G S=occurrences P G C+occurrences P G (S\C) := by
  classical
  have eq : copies P G S=copies P G C∪copies P G (S\C) := by
    ext U
    rw [mem_union,mem_copies,mem_copies,mem_copies]
    constructor
    · rintro ⟨s,c⟩
      obtain a|b := connected_subset_side s sep ((copy_connected_iff c).mp pc)
      · exact Or.inl ⟨a,c⟩
      · exact Or.inr ⟨b,c⟩
    · rintro (⟨s,c⟩|⟨s,c⟩)
      · exact ⟨s.trans cs,c⟩
      · exact ⟨s.trans sdiff_subset,c⟩
  have dc : Disjoint (copies P G C) (copies P G (S\C)) := by
    apply Finset.disjoint_left.mpr
    intro U a b
    obtain ⟨ac,copy⟩ := mem_copies.mp a
    have bc := (mem_copies.mp b).1
    obtain ⟨v⟩ := pc.nonempty
    obtain ⟨r,_⟩ := copy
    exact (mem_sdiff.mp (bc (r v).prop)).2 (ac (r v).prop)
  rw [occurrences,eq,card_union_of_disjoint dc]
  rfl

#print axioms occurrences_split
end DagKelly
