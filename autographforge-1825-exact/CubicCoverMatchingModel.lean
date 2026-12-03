import PathMatchingCover

namespace CubicCoverMatchingCounterexample
open Finset SimpleGraph ClawFreeTree
open scoped Sym2 BigOperators
set_option maxHeartbeats 18000000
set_option maxRecDepth 25000
set_option linter.unusedSimpArgs false

abbrev V := Fin 28

def bID (v : V) : ℕ := (v.val-1)/9
def port (v : V) : ℕ := (v.val-1)%9

def link (a b : ℕ) : Prop :=
  (a=0 ∧ b=3) ∨ (a=1 ∧ b=6) ∨ (a=4 ∧ b=7) ∨ (a=5 ∧ b=8)

instance (a b : ℕ) : Decidable (link a b) := by unfold link; infer_instance

def base (a b : V) : Prop :=
  (a=0 ∧ b≠0 ∧ port b=2) ∨
    (a≠0 ∧ b≠0 ∧ bID a=bID b ∧ (port a/3=port b/3 ∨ link (port a) (port b)))

instance (a b : V) : Decidable (base a b) := by unfold base; infer_instance

def G : SimpleGraph V where
  Adj a b := a≠b ∧ (base a b ∨ base b a)
  symm := ⟨fun _ _ e=>⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance : DecidableRel G.Adj := fun a b=>
  inferInstanceAs (Decidable (a≠b ∧ (base a b ∨ base b a)))

theorem cubic : ∀ v : V,G.degree v=3 := by
  intro v; fin_cases v <;> decide +kernel

private def escapes : Array (V×V) := #[(3,12),(2,4),(1,7),(0,1),(1,5),(4,8),(4,9),(2,8),(5,7),(6,7),(11,13),(10,16),(0,10),(10,14),(13,17),(13,18),(11,17),(14,16),(15,16),(20,22),(19,25),(0,19),(19,23),(22,26),(22,27),(20,26),(23,25),(24,25)]
private def escape (a : V) : V×V := escapes[a.val]?.getD (0,0)

private theorem escape_ok : ∀ a : V,
    let (b,c) := escape a
    b≠c ∧ G.Adj a b ∧ G.Adj a c ∧ ¬G.Adj b c := by decide +kernel

private theorem not_neighborhood_clique (a : V) : ∃ b c : V,
    b≠c ∧ G.Adj a b ∧ G.Adj a c ∧ ¬G.Adj b c :=
  ⟨(escape a).1,(escape a).2,by simpa only [Prod.eta] using escape_ok a⟩

theorem k4free : G.CliqueFree 4 := by
  intro S h
  obtain ⟨a,ha⟩ := card_pos.mp (by rw [h.card_eq]; decide : 0<S.card)
  have three : (S.erase a).card=3 := by rw [card_erase_of_mem ha,h.card_eq]
  have sub : S.erase a⊆G.neighborFinset a := by
    intro x hx
    have m := mem_erase.mp hx
    exact G.mem_neighborFinset a x |>.mpr (h.isClique ha m.2 m.1.symm)
  have eq : S.erase a=G.neighborFinset a := eq_of_subset_of_card_le sub (by
    rw [three,card_neighborFinset_eq_degree,cubic])
  obtain ⟨b,c,ne,ab,ac,nbc⟩ := not_neighborhood_clique a
  have mb : b∈S.erase a := eq.symm ▸ (G.mem_neighborFinset _ _).mpr ab
  have mc : c∈S.erase a := eq.symm ▸ (G.mem_neighborFinset _ _).mpr ac
  exact nbc (h.isClique (mem_of_mem_erase mb) (mem_of_mem_erase mc) ne)

private def parent : V → V
  | 0 => 0
  | v => if port v=2 then 0 else
      if port v=0 ∨ port v=1 then ⟨9*bID v+3,by have h := v.isLt; unfold bID; omega⟩ else
      if port v<6 then ⟨9*bID v+1,by have h := v.isLt; unfold bID; omega⟩ else
      ⟨9*bID v+2,by have h := v.isLt; unfold bID; omega⟩

private def rank (v : V) : ℕ :=
  if v=0 then 0 else if port v=2 then 1 else if port v<3 then 2
    else if port v=3 ∨ port v=6 then 3 else 4

private def step (v : V) : V :=
  if port v=4 ∨ port v=5 then ⟨9*bID v+4,by have h := v.isLt; unfold bID; omega⟩
  else if port v=7 ∨ port v=8 then ⟨9*bID v+7,by have h := v.isLt; unfold bID; omega⟩
  else parent v

private theorem step_ok : ∀ v : V,v≠0 → G.Adj v (step v) ∧ rank (step v)<rank v := by
  decide +kernel

theorem connected : G.Connected := by
  have aux (n : ℕ) : ∀ v : V,rank v=n → G.Reachable v 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases z : v=0
      · subst v; exact Reachable.refl _
      · obtain ⟨e,d⟩ := step_ok v z
        exact e.reachable.trans (ih _ (hv ▸ d) _ rfl)
  have r (v : V) := aux (rank v) v rfl
  exact ⟨fun x y=>(r x).trans (r y).symm⟩


#print axioms connected
#print axioms k4free
end CubicCoverMatchingCounterexample
