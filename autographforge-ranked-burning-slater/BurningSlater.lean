import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Linarith

/-! No function of the Slater number bounds the burning number, already
on connected lollipops. AutoGraphForge ranked audit entries 16 and 17. -/
namespace BurningSlater
open Finset
abbrev V (k : ℕ) := Fin (k+2) ⊕ Fin (k+2)

def adjacent {k : ℕ} : V k → V k → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr j => i = 0 ∧ j = 0
  | .inr j, .inl i => i = 0 ∧ j = 0
  | .inr i, .inr j => i.val+1 = j.val ∨ j.val+1 = i.val

instance {k : ℕ} : DecidableRel (@adjacent k) := fun x y => by
  cases x <;> cases y <;> unfold adjacent <;> infer_instance

def G (k : ℕ) : SimpleGraph (V k) where
  Adj := adjacent
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp only [adjacent] at * <;> grind⟩
  loopless := ⟨fun x => by cases x <;> simp [adjacent]⟩

instance {k : ℕ} : DecidableRel (G k).Adj := inferInstanceAs (DecidableRel (@adjacent k))

private theorem path_to_root (k : ℕ) (i : ℕ) (hi : i < k+2) :
    (G k).Reachable (.inr ⟨i,hi⟩) (.inl 0) := by
  induction i with
  | zero => apply SimpleGraph.Adj.reachable; exact ⟨rfl,rfl⟩
  | succ i ih =>
    have h : i < k+2 := by omega
    apply SimpleGraph.Reachable.trans _ (ih h)
    apply SimpleGraph.Adj.reachable
    exact Or.inr rfl

theorem connected (k : ℕ) : (G k).Connected := by
  have reach (u : V k) : (G k).Reachable u (.inl 0) := by
    cases u with
    | inr i => exact path_to_root k i i.isLt
    | inl i =>
      by_cases h : i = 0
      · subst i; exact .rfl
      · apply SimpleGraph.Adj.reachable; exact h
  constructor
  intro u v
  exact (reach u).trans (reach v).symm

/-- Slater's degree-sum criterion. Existence of a set of size s is equivalent
to the sum of the s largest degrees plus s being at least the graph's order. -/
def SlaterWitness {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj] (S : Finset α) : Prop :=
  Fintype.card α ≤ S.card + ∑ v ∈ S, H.degree v

theorem core_degree (k : ℕ) (i : Fin (k+2)) : k+1 ≤ (G k).degree (.inl i) := by
  let f (j : Fin (k+1)) : (G k).neighborSet (.inl i) := ⟨.inl (i.succAbove j), Fin.ne_succAbove i j⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Fin.succAbove_right_injective (p:=i)
    exact Sum.inl.inj (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] using hc

theorem slater_two_witness (k : ℕ) :
    ∃ S : Finset (V k), S.card = 2 ∧ SlaterWitness (G k) S := by
  let a : V k := .inl 0
  let b : V k := .inl 1
  have hab : a ≠ b := fun he => Fin.zero_ne_one (Sum.inl.inj he)
  refine ⟨{a,b},by simp [hab],?_⟩
  have ha := core_degree k 0
  have hb := core_degree k 1
  change Fintype.card (V k) ≤ ({a,b} : Finset _).card + ∑ v ∈ ({a,b} : Finset _), (G k).degree v
  simp [hab, V]
  dsimp [a,b]
  omega

/-- A necessary burning condition: a k-round schedule covers the graph by
balls of radii k-1,k-2,...,0, regardless of ignition exclusions. -/
def BurnsIn {α : Type*} (H : SimpleGraph α) (b : ℕ) : Prop :=
  ∃ source : Fin b → α, ∀ v, ∃ i : Fin b, H.dist v (source i) ≤ b-1-i.val

def height {k : ℕ} : V k → ℕ
  | .inl _ => 0
  | .inr i => i.val+1

private theorem adjacent_heights {k : ℕ} {u v : V k} (h : (G k).Adj u v) :
    height u ≤ height v + 1 ∧ height v ≤ height u + 1 := by
  cases u <;> cases v <;> simp [G, adjacent, height] at * <;> omega

private theorem walk_heights {k : ℕ} {u v : V k} (p : (G k).Walk u v) :
    height u ≤ height v+p.length ∧ height v ≤ height u+p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := adjacent_heights h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem distance_heights {k : ℕ} (u v : V k) :
    height u ≤ height v+(G k).dist u v ∧ height v ≤ height u+(G k).dist u v := by
  obtain ⟨p,hp⟩ := (connected k).exists_walk_length_eq_dist u v
  simpa [hp] using walk_heights p

/-- Each source can cover at most one of b+1 separated path vertices. -/
theorem not_burns (b : ℕ) (k : ℕ) (hk : b*(2*b+1) ≤ k) : ¬ BurnsIn (G k) b := by
  rintro ⟨source,hs⟩
  let mark (j : Fin (b+1)) : V k := .inr ⟨j.val*(2*b+1),by
    have := Nat.mul_le_mul_right (2*b+1) (show j.val ≤ b by omega)
    omega⟩
  choose f hf using fun j : Fin (b+1) => hs (mark j)
  have hinj : Function.Injective f := by
    intro i j he
    have hsi := hf i
    have hsj := hf j
    have hi := distance_heights (mark i) (source (f i))
    have hj := distance_heights (mark j) (source (f j))
    rw [he] at hsi hi
    change i.val*(2*b+1)+1 ≤ _ ∧ _ ≤ i.val*(2*b+1)+1+_ at hi
    change j.val*(2*b+1)+1 ≤ _ ∧ _ ≤ j.val*(2*b+1)+1+_ at hj
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have hstep := Nat.mul_le_mul_right (2*b+1) (show i.val+1 ≤ j.val by omega)
      rw [Nat.add_mul,one_mul] at hstep
      omega
    · have hstep := Nat.mul_le_mul_right (2*b+1) (show j.val+1 ≤ i.val by omega)
      rw [Nat.add_mul,one_mul] at hstep
      omega
  have hn := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hn
  omega

theorem unbounded_at_slater_two (b : ℕ) :
    ∃ k : ℕ, (G k).Connected ∧ (∃ S, S.card = 2 ∧ SlaterWitness (G k) S) ∧
      ∀ r ≤ b, ¬ BurnsIn (G k) r := by
  refine ⟨b*(2*b+1),connected _,slater_two_witness _,?_⟩
  intro r hr
  apply not_burns
  exact Nat.mul_le_mul hr (by omega)

noncomputable def slaterNumber (k : ℕ) : ℕ :=
  sInf {s | ∃ S : Finset (V k), S.card = s ∧ SlaterWitness (G k) S}

/-- Ball-cover definition of the burning number for a connected graph. -/
noncomputable def burningNumber (k : ℕ) : ℕ := sInf {b | BurnsIn (G k) b}

private theorem burning_attained (k : ℕ) : BurnsIn (G k) (burningNumber k) := by
  apply Nat.sInf_mem (s:={b | BurnsIn (G k) b})
  let e := Fintype.equivFin (V k)
  refine ⟨_, e.symm, ?_⟩
  intro v
  refine ⟨e v,?_⟩
  rw [e.symm_apply_apply,SimpleGraph.dist_self]
  exact Nat.zero_le _

theorem slater_le_two (k : ℕ) : slaterNumber k ≤ 2 :=
  Nat.sInf_le (s:= {s | ∃ S : Finset (V k), S.card = s ∧ SlaterWitness (G k) S})
    (slater_two_witness k)

theorem numerical_gap (b : ℕ) :
    ∃ k, (G k).Connected ∧ slaterNumber k ≤ 2 ∧ b < burningNumber k := by
  obtain ⟨k,hc,_,hb⟩ := unbounded_at_slater_two b
  refine ⟨k,hc,slater_le_two k,?_⟩
  by_contra! h
  exact hb _ h (burning_attained _)

/-- Both equivalent ranked entries fail on the same connected nontrivial graph. -/
theorem ranked_counterexample :
    ∃ k, (G k).Connected ∧ 1 < Fintype.card (V k) ∧
      ¬ burningNumber k ≤ slaterNumber k+1 ∧ ¬ burningNumber k-1 ≤ slaterNumber k := by
  obtain ⟨k,hc,hs,hb⟩ := numerical_gap 3
  refine ⟨k,hc,?_,by omega,by omega⟩
  simp [V]
  omega

#print axioms ranked_counterexample
#print axioms numerical_gap
#print axioms unbounded_at_slater_two
end BurningSlater
