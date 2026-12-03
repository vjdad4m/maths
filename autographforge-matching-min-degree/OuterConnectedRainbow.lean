import OuterTreeSize
import DegreeTwoDomination

namespace OuterConnectedRainbow
open SimpleGraph MatchingTotal Finset RainbowExtension
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open MaximumMatchingAugment.OuterConnectedIndependence (dominates_card_bound)
open private complement_degree_bound from OuterConnectedIndependence
open private chooseMin from OuterTreeSize

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem two_rainbow_bound (cap : ∀ a,G.degree a≤3) {D : Finset V} (ok : OuterConnected G D) :
    rainbowNumber G 2≤2*D.card := by
  classical
  let R : Finset V := Dᶜ
  let J := G.induce (R:Set V)
  have e : (R:Set V)={v | v∉D} := by ext v; simp [R]
  have co : J.Connected := by unfold J; rw [e]; exact ok.2
  obtain ⟨S,domS,bound⟩ := DegreeTwoDomination.connected_bound J co
    (fun v=>complement_degree_bound G cap ok.1 v)
  let em : R ↪ V := ⟨Subtype.val,fun _ _ h=>Subtype.ext h⟩
  let X := S.map em
  have XS : X.card≤D.card := by
    have r := dominates_card_bound G cap ok.1
    change S.card≤(Fintype.card (↥R)+2)/3 at bound
    rw [Fintype.card_coe] at bound
    rw [show X.card=S.card by simp [X]]
    change R.card≤3*D.card at r
    omega
  let label (v : V) : Option (Fin 2) :=
    if v∈D then some 0 else if v∈X then some 1 else none
  have good : Rainbow G label := by
    intro v blank i
    have vd : v∉D := fun p=>by simp [label,p] at blank
    have vx : v∉X := fun p=>by simp [label,vd,p] at blank
    fin_cases i
    · obtain ⟨a,ma,e⟩ := (ok.1 v).resolve_left vd
      exact ⟨a,e,by simp [label,ma]⟩
    · let w : R := ⟨v,mem_compl.mpr vd⟩
      have ws : w∉S := fun p=>vx (mem_map.mpr ⟨w,p,rfl⟩)
      obtain ⟨a,ma,e⟩ := (domS w).resolve_left ws
      have am : a.val∈X := mem_map.mpr ⟨a,ma,rfl⟩
      have ad : a.val∉D := mem_compl.mp a.prop
      exact ⟨a.val,e,by simp [label,ad,am]⟩
  have wt : weight label≤D.card+X.card := by
    have sub : (univ.filter fun a=>label a≠none)⊆D∪X := by
      intro a h
      by_contra ht
      have d : a∉D := fun q=>ht (mem_union_left _ q)
      have x : a∉X := fun q=>ht (mem_union_right _ q)
      exact (mem_filter.mp h).2 (by simp [label,d,x])
    exact (card_le_card sub).trans (card_union_le _ _)
  have le : rainbowNumber G 2≤weight label :=
    Nat.sInf_le (s:={n | ∃ l : V→Option (Fin 2), Rainbow G l ∧ weight l=n}) ⟨label,good,rfl⟩
  omega

theorem row5348 (valid : ∃ D,OuterConnected G D)
    (h : 2*outerNumber G<rainbowNumber G 2) : ¬∀ a,G.degree a≤3 := by
  intro cap
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  have b := two_rainbow_bound G cap ok
  omega

#print axioms row5348
end OuterConnectedRainbow
