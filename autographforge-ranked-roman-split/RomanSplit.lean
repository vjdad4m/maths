import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! AutoGraphForge ranks 67/68. Each block contains five clique vertices and
one independent vertex for each pair of them. All clique vertices in all
blocks form one clique. In each block a Roman function costs at least seven,
but a double-Roman function of weight ten per block is explicit. -/
namespace RomanSplit
open Finset
abbrev E := ↥((univ : Finset (Fin 5)).powersetCard 2)
abbrev V (t : ℕ) := Fin t × (Fin 5 ⊕ E)

def adjacent {t : ℕ} : V t → V t → Prop
 | (a,.inl i),(b,.inl j) => (a,i) ≠ (b,j)
 | (a,.inl i),(b,.inr e) => a=b ∧ i ∈ e.val
 | (a,.inr e),(b,.inl i) => a=b ∧ i ∈ e.val
 | (_, .inr _),(_, .inr _) => False

instance {t : ℕ} : DecidableRel (@adjacent t) := fun ⟨_,x⟩ ⟨_,y⟩ => by
  cases x <;> cases y <;> unfold adjacent <;> infer_instance

def G (t : ℕ) : SimpleGraph (V t) where
  Adj := adjacent
  symm := ⟨fun ⟨_,x⟩ ⟨_,y⟩ h => by cases x <;> cases y <;> simp only [adjacent] at * <;> grind⟩
  loopless := ⟨fun ⟨_,x⟩ => by cases x <;> simp [adjacent]⟩

instance {t : ℕ} : DecidableRel (G t).Adj := inferInstanceAs (DecidableRel (@adjacent t))

def core {t : ℕ} (x : V t) := ∃ i : Fin 5, x.2 = Sum.inl i

private theorem adjacent_core {t : ℕ} {u v : V t} (hu : ¬core u) (h : (G t).Adj u v) : core v := by
  rcases u with ⟨a,i|e⟩ <;> rcases v with ⟨b,j|f⟩ <;> simp [core, G, adjacent] at *

private theorem core_clique {t : ℕ} {u v : V t} (hu : core u) (hv : core v) (hne : u≠v) :
    (G t).Adj u v := by
  rcases u with ⟨a,i|e⟩ <;> rcases v with ⟨b,j|f⟩ <;>
    simp [core, G, adjacent] at *
  grind

/-- Chordal in the literal forbidden-induced-cycle sense. -/
def Chordal {α : Type*} (H : SimpleGraph α) : Prop :=
  ∀ n : ℕ, IsEmpty (SimpleGraph.cycleGraph (n+4) ↪g H)

theorem chordal (t : ℕ) : Chordal (G t) := by
  intro n
  constructor
  intro f
  obtain ⟨i,hi⟩ : ∃ i : Fin (n+4), ∀ j, (SimpleGraph.cycleGraph (n+4)).Adj i j → core (f j) := by
    by_cases h : ∀ i, core (f i)
    · exact ⟨0,fun j _ => h j⟩
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,fun j hj => adjacent_core hi (f.map_rel_iff.mpr hj)⟩
  let a := i-1
  let b := i+1
  have ha : (SimpleGraph.cycleGraph (n+4)).Adj i a := by
    apply SimpleGraph.cycleGraph_adj.mpr; left; dsimp [a]; abel
  have hb : (SimpleGraph.cycleGraph (n+4)).Adj i b := by
    apply SimpleGraph.cycleGraph_adj.mpr; right; dsimp [b]; abel
  have hz2 : (2 : Fin (n+4)) ≠ 0 := by exact ne_of_beq_false rfl
  have hz3 : (3 : Fin (n+4)) ≠ 0 := by exact ne_of_beq_false rfl
  have hz1 : (1 : Fin (n+4)) ≠ 0 := by exact ne_of_beq_false rfl
  have hne : a ≠ b := by
    intro he
    apply hz2
    calc (2:Fin (n+4)) = b-a := by dsimp [a,b]; abel
         _ = 0 := by rw [he,sub_self]
  have hadj := f.map_rel_iff.mp (core_clique (hi a ha) (hi b hb) (fun h => hne (f.injective h)))
  rcases SimpleGraph.cycleGraph_adj.mp hadj with e | e
  · apply hz3
    calc (3:Fin (n+4)) = 1-(a-b) := by dsimp [a,b]; abel
         _ = 0 := by rw [e,sub_self]
  · apply hz1
    calc (1:Fin (n+4)) = (b-a)-1 := by dsimp [a,b]; abel
         _ = 0 := by rw [e,sub_self]

def Roman {α : Type*} (H : SimpleGraph α) (f : α → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ ∀ v, f v=0 → ∃ w, H.Adj v w ∧ f w=2

def DoubleRoman {α : Type*} (H : SimpleGraph α) (f : α → ℕ) : Prop :=
  (∀ v, f v ≤ 3) ∧
  (∀ v, f v=0 → (∃ w, H.Adj v w ∧ f w=3) ∨
    ∃ x y, x≠y ∧ H.Adj v x ∧ H.Adj v y ∧ f x=2 ∧ f y=2) ∧
  ∀ v, f v=1 → ∃ w, H.Adj v w ∧ 2 ≤ f w

private theorem five_core_count :
    ∀ S : Finset (Fin 5), 7 ≤
       (∑ i : Fin 5, if i ∈ S then 2 else 0) +
       (∑ e : E, if Disjoint e.val S then 1 else 0) := by decide +kernel

theorem roman_lower (t : ℕ) (f : V t → ℕ) (hf : Roman (G t) f) : 7*t ≤ ∑ v, f v := by
  have block (a : Fin t) : 7 ≤ ∑ x, f (a,x) := by
    let S := univ.filter fun i : Fin 5 => f (a,.inl i) = 2
    have hc (i : Fin 5) : (if i ∈ S then 2 else 0) ≤ f (a,.inl i) := by
      by_cases h : f (a,.inl i)=2 <;> simp [S,h]
    have he (e : E) : (if Disjoint e.val S then 1 else 0) ≤ f (a,.inr e) := by
      by_cases hd : Disjoint e.val S
      · simp only [hd,if_true]
        by_contra! h
        obtain ⟨⟨b,w⟩,hadj,hw⟩ := hf.2 (a,.inr e) (by omega)
        cases w with
        | inr j => exact hadj
        | inl i =>
          change a=b ∧ i∈e.val at hadj
          obtain ⟨rfl,hi⟩ := hadj
          exact Finset.disjoint_left.mp hd hi (by simp [S,hw])
      · simp [hd]
    rw [Fintype.sum_sum_type]
    exact (five_core_count S).trans (Nat.add_le_add (sum_le_sum fun i _ => hc i) (sum_le_sum fun e _ => he e))
  rw [Fintype.sum_prod_type]
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=univ) (fun a _ => block a)

def twoCores {t : ℕ} (v : V t) : ℕ := Sum.elim (fun _ => 2) (fun _ => 0) v.2

theorem double_witness (t : ℕ) : DoubleRoman (G t) twoCores ∧ (∑ v : V t, twoCores v) = 10*t := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · rintro ⟨_,i|e⟩ <;> norm_num [twoCores]
    · rintro ⟨a,i|e⟩ h
      · contradiction
      · obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp e.property).2
        right
        refine ⟨(a,.inl i),(a,.inl j),?_,?_,?_,rfl,rfl⟩
        · intro h; exact hij (Sum.inl.inj (congrArg Prod.snd h))
        · exact ⟨rfl,by rw [he]; simp⟩
        · exact ⟨rfl,by rw [he]; simp⟩
    · rintro ⟨_,i|e⟩ h <;> simp [twoCores] at h
  · simp [twoCores,Fintype.sum_prod_type,Fintype.sum_sum_type,Nat.mul_comm]


noncomputable def romanNumber (t : ℕ) : ℕ := sInf {k | ∃ f, Roman (G t) f ∧ (∑ v, f v)=k}
noncomputable def doubleNumber (t : ℕ) : ℕ := sInf {k | ∃ f, DoubleRoman (G t) f ∧ (∑ v, f v)=k}

theorem roman_number_lower (t : ℕ) : 7*t ≤ romanNumber t := by
  let A : Set ℕ := {k | ∃ f, Roman (G t) f ∧ (∑ v, f v)=k}
  have hA : A.Nonempty := by
    refine ⟨_, fun _ => 1, ⟨fun _ => by change 1 ≤ 2; decide, fun _ h => False.elim (Nat.one_ne_zero h)⟩, rfl⟩
  obtain ⟨f,hf,hw⟩ := Nat.sInf_mem (s:=A) hA
  change 7*t ≤ sInf A
  exact hw ▸ roman_lower t f hf

theorem double_number_upper (t : ℕ) : doubleNumber t ≤ 10*t := by
  apply Nat.sInf_le (s:={k | ∃ f, DoubleRoman (G t) f ∧ (∑ v, f v)=k})
  exact ⟨_,double_witness t⟩

/-- After clearing denominators the deficit is at least t, hence unbounded. -/
theorem unbounded_deficit (t : ℕ) :
    Chordal (G t) ∧ 2*doubleNumber t+t ≤ 3*romanNumber t := by
  have := roman_number_lower t
  have := double_number_upper t
  exact ⟨chordal t,by omega⟩

theorem ranked_counterexample :
    Chordal (G 1) ∧ 1 < Fintype.card (V 1) ∧
    ¬ ((3/2:ℚ)*romanNumber 1 ≤ doubleNumber 1) ∧
    ¬ ((romanNumber 1:ℚ) ≤ (2/3:ℚ)*doubleNumber 1) := by
  obtain ⟨hc,hd⟩ := unbounded_deficit 1
  have hq : (2:ℚ)*doubleNumber 1+1 ≤ 3*romanNumber 1 := by exact_mod_cast hd
  exact ⟨hc,by decide +kernel,by linarith,by linarith⟩

#print axioms ranked_counterexample
#print axioms unbounded_deficit
end RomanSplit
