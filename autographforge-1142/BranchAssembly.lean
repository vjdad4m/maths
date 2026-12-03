import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! Two elementary constructions for one-port cubic components. -/
namespace CubicAttachment.BranchAssembly
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable (G : SimpleGraph U) (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (p : U) (q : V)

private theorem degree_sum {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (a : W) :
    J.degree a = ∑ i : W,if J.Adj a i then 1 else 0 := by
  rw [←card_neighborFinset_eq_degree,card_eq_sum_ones,←sum_filter]
  congr 1
  ext b
  simp only [J.mem_neighborFinset,mem_filter,mem_univ,true_and]

def joinedAdj : U⊕V → U⊕V → Prop
  | .inl a,.inl b => G.Adj a b
  | .inr a,.inr b => H.Adj a b
  | .inl a,.inr b => a=p ∧ b=q
  | .inr b,.inl a => a=p ∧ b=q

instance (x y : U⊕V) : Decidable (joinedAdj G H p q x y) := by
  cases x <;> cases y <;> unfold joinedAdj <;> infer_instance

def join : SimpleGraph (U⊕V) where
  Adj := joinedAdj G H p q
  symm := ⟨by rintro (a|a) (b|b) h; exact G.adj_symm h; exact h; exact h; exact H.adj_symm h⟩
  loopless := ⟨by rintro (a|a) h; exact G.loopless.irrefl a h; exact H.loopless.irrefl a h⟩

instance : DecidableRel (join G H p q).Adj := fun a b=>inferInstanceAs (Decidable (joinedAdj G H p q a b))

def forkAdj : Option (U⊕V) → Option (U⊕V) → Prop
  | .some (.inl a),.some (.inl b) => G.Adj a b
  | .some (.inr a),.some (.inr b) => H.Adj a b
  | none,.some (.inl a) => a=p
  | .some (.inl a),none => a=p
  | none,.some (.inr b) => b=q
  | .some (.inr b),none => b=q
  | _,_ => False

instance (x y : Option (U⊕V)) : Decidable (forkAdj G H p q x y) := by
  rcases x with _|(a|a) <;> rcases y with _|(b|b) <;> unfold forkAdj <;> infer_instance

def fork : SimpleGraph (Option (U⊕V)) where
  Adj := forkAdj G H p q
  symm := ⟨by
    rintro (_|(a|a)) (_|(b|b)) h
    all_goals try exact h
    · exact G.adj_symm h
    · exact H.adj_symm h⟩
  loopless := ⟨by
    rintro (_|(a|a)) h
    · exact h
    · exact G.loopless.irrefl a h
    · exact H.loopless.irrefl a h⟩

instance : DecidableRel (fork G H p q).Adj := fun a b=>inferInstanceAs (Decidable (forkAdj G H p q a b))

theorem join_degree (dG : ∀ a,G.degree a=if a=p then 2 else 3)
    (dH : ∀ b,H.degree b=if b=q then 2 else 3) :
    ∀ x,(join G H p q).degree x=3 := by
  rintro (a|b)
  · rw [degree_sum,Fintype.sum_sum_type]
    change (∑ x : U,if G.Adj a x then 1 else 0)+(∑ y : V,if a=p ∧ y=q then 1 else 0)=3
    rw [←degree_sum G]
    by_cases e : a=p <;> simp [dG,e]
  · rw [degree_sum,Fintype.sum_sum_type]
    change (∑ x : U,if x=p ∧ b=q then 1 else 0)+(∑ y : V,if H.Adj b y then 1 else 0)=3
    rw [←degree_sum H]
    by_cases e : b=q <;> simp [dH,e]

theorem fork_degree (dG : ∀ a,G.degree a=if a=p then 2 else 3)
    (dH : ∀ b,H.degree b=if b=q then 2 else 3) :
    ∀ x,(fork G H p q).degree x=if x=none then 2 else 3 := by
  rintro (_|(a|b))
  · rw [degree_sum,Fintype.sum_option,Fintype.sum_sum_type]
    change 0+((∑ x : U,if x=p then (1:ℕ) else 0)+(∑ y : V,if y=q then 1 else 0))=2
    simp
  · rw [degree_sum,Fintype.sum_option,Fintype.sum_sum_type]
    change (if a=p then 1 else 0)+((∑ x : U,if G.Adj a x then 1 else 0)+(∑ _y : V,(0:ℕ)))=3
    rw [←degree_sum G]
    by_cases e : a=p <;> simp [dG,e]
  · rw [degree_sum,Fintype.sum_option,Fintype.sum_sum_type]
    change (if b=q then 1 else 0)+((∑ _x : U,(0:ℕ))+(∑ y : V,if H.Adj b y then 1 else 0))=3
    rw [←degree_sum H]
    by_cases e : b=q <;> simp [dH,e]

theorem join_tri
    (tG : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (tH : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c) :
    ∀ a b c,(join G H p q).Adj a b→(join G H p q).Adj a c→¬(join G H p q).Adj b c := by
  rintro (a|a) (b|b) (c|c) ab ac bc
  all_goals simp only [join,joinedAdj] at ab ac bc
  all_goals first | exact tG _ _ _ ab ac bc | exact tH _ _ _ ab ac bc | grind [G.loopless.irrefl,H.loopless.irrefl]

theorem fork_tri
    (tG : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (tH : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c) :
    ∀ a b c,(fork G H p q).Adj a b→(fork G H p q).Adj a c→¬(fork G H p q).Adj b c := by
  rintro (_|(a|a)) (_|(b|b)) (_|(c|c)) ab ac bc
  all_goals simp only [fork,forkAdj] at ab ac bc
  all_goals first | exact tG _ _ _ ab ac bc | exact tH _ _ _ ab ac bc | grind [G.loopless.irrefl,H.loopless.irrefl]

def joinLeft : G →g join G H p q := ⟨Sum.inl,fun h=>h⟩
def joinRight : H →g join G H p q := ⟨Sum.inr,fun h=>h⟩
def forkLeft : G →g fork G H p q := ⟨some ∘ Sum.inl,fun h=>h⟩
def forkRight : H →g fork G H p q := ⟨some ∘ Sum.inr,fun h=>h⟩

theorem join_connected (cG : G.Connected) (cH : H.Connected) : (join G H p q).Connected := by
  have bridge : (join G H p q).Adj (.inl p) (.inr q) := ⟨rfl,rfl⟩
  have reaches (x : U⊕V) : (join G H p q).Reachable x (.inl p) := by
    rcases x with a|a
    · exact (cG a p).map (joinLeft G H p q)
    · exact ((cH a q).map (joinRight G H p q)).trans bridge.symm.reachable
  let _ : Nonempty (U⊕V) := ⟨.inl p⟩
  exact ⟨fun a b=>(reaches a).trans (reaches b).symm⟩

theorem fork_connected (cG : G.Connected) (cH : H.Connected) : (fork G H p q).Connected := by
  have eg : (fork G H p q).Adj (.some (.inl p)) none := rfl
  have eh : (fork G H p q).Adj (.some (.inr q)) none := rfl
  have reaches (x : Option (U⊕V)) : (fork G H p q).Reachable x none := by
    rcases x with _|(a|a)
    · exact .rfl
    · exact ((cG a p).map (forkLeft G H p q)).trans eg.reachable
    · exact ((cH a q).map (forkRight G H p q)).trans eh.reachable
  exact ⟨fun a b=>(reaches a).trans (reaches b).symm⟩

#print axioms join_degree
#print axioms fork_degree
#print axioms join_connected
#print axioms fork_connected
end CubicAttachment.BranchAssembly
