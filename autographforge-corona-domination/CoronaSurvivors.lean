import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

/-! Exact counterexamples to three domination bounds in AutoGraphForge's
`results/conjecturing_survivors.json` (target `gamma`, direction `upper`).
The graph is the corona K₅ ⊙ K₁, not an unrestricted invariant tuple.
Its dominating sets meet every core–pendant pair. -/
namespace CoronaSurvivors
open Finset

abbrev V (m : ℕ) := Fin m × Bool

/-- false = clique vertex, true = its pendant leaf. -/
def corona (m : ℕ) : SimpleGraph (V m) where
  Adj x y := (x.2 = false ∧ y.2 = false ∧ x.1 ≠ y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨fun x y h => by
    rcases h with ⟨hx,hy,h⟩|⟨he,h⟩
    · exact Or.inl ⟨hy,hx,h.symm⟩
    · exact Or.inr ⟨he.symm,h.symm⟩⟩
  loopless := ⟨fun x => by simp⟩

instance (m : ℕ) : DecidableRel (corona m).Adj := fun _x _y => inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _)))

def Dominates {α : Type*} [DecidableEq α] (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

/-- On every corona, a dominating set has at least one representative per pair. -/
theorem dominating_lower (m : ℕ) {S : Finset (V m)} (h : Dominates (corona m) S) : m ≤ S.card := by
  have hall : S.image Prod.fst = univ := by
    apply eq_univ_of_forall
    intro i
    rcases h (i,true) with hi | ⟨u,hu,hadj⟩
    · exact mem_image.mpr ⟨(i,true),hi,rfl⟩
    · change (true = false ∧ _ ∧ _) ∨ (i = u.1 ∧ _) at hadj
      rcases hadj with ⟨h,_,_⟩ | ⟨he,_⟩
      · contradiction
      · exact mem_image.mpr ⟨u,hu,he.symm⟩
  have hcard := card_image_le (s:=S) (f:=Prod.fst)
  simpa [hall] using hcard

def cores (m : ℕ) : Finset (V m) := (univ : Finset (Fin m)).image (fun i => (i,false))
theorem cores_card (m : ℕ) : (cores m).card = m := by
  have h : Function.Injective (fun i : Fin m => (i,false)) := fun i j he => congrArg Prod.fst he
  simp [cores, card_image_of_injective _ h]

theorem cores_dominate (m : ℕ) : Dominates (corona m) (cores m) := by
  rintro ⟨i,b⟩
  have hc : (i,false) ∈ cores m := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  cases b
  · exact Or.inl hc
  · exact Or.inr ⟨_,hc,Or.inr ⟨rfl,Bool.noConfusion⟩⟩

private theorem to_core (m : ℕ) (v : V m) : (corona m).Reachable v (v.1,false) := by
  rcases v with ⟨i,b⟩; cases b
  · exact .rfl
  · apply SimpleGraph.Adj.reachable; exact Or.inr ⟨rfl,Bool.noConfusion⟩

theorem connected (m : ℕ) [NeZero m] : (corona m).Connected := by
  constructor
  intro u v
  apply (to_core m u).trans
  apply SimpleGraph.Reachable.trans _ (to_core m v).symm
  by_cases he : u.1 = v.1
  · rw [he]
  · apply SimpleGraph.Adj.reachable; exact Or.inl ⟨rfl,rfl,he⟩

/-- Ordinary arithmetic mean degree, counted by adjacency incidence. -/
def meanDegree {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : ℚ := (∑ v, ((univ.filter (G.Adj v)).card : ℚ)) / (Fintype.card α : ℚ)

theorem mean_five : meanDegree (corona 5) = 3 := by decide +kernel

/-- Explicit mutually compatible witnesses disproving all three source inequalities. -/
theorem three_false_bounds :
    let G := corona 5
    let n : ℕ := Fintype.card (V 5)
    let d := meanDegree G
    G.Connected ∧
    (∃ S : Finset (V 5), Dominates G S ∧ S.card = 5) ∧
    (∀ S : Finset (V 5), Dominates G S →
      ⌈(n : ℚ) / d⌉₊ < S.card ∧
      ⌈((n : ℚ) - 1) / d⌉₊ < S.card ∧
      ⌈(n : ℚ) / (⌈d⌉ : ℤ)⌉₊ < S.card) := by
  dsimp only
  refine ⟨connected 5, ⟨cores 5,cores_dominate 5,cores_card 5⟩, ?_⟩
  intro S hs
  have h := dominating_lower 5 hs
  rw [mean_five]
  have hn : Fintype.card (V 5) = 10 := by decide
  rw [hn]
  norm_num
  have he : ⌈(10 : ℚ) / 3⌉₊ = 4 := by decide +kernel
  omega

#print axioms three_false_bounds
end CoronaSurvivors
