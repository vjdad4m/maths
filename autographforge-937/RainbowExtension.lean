import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Adding one singleton rainbow color, with a bound on the number of
newly colored vertices in terms of neighborhood independence. -/
namespace RainbowExtension
open Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Rainbow {k : ℕ} (r : V → Option (Fin k)) : Prop :=
  ∀ x, r x=none → ∀ i, ∃ y, G.Adj x y ∧ r y=some i

def weight {k : ℕ} (r : V → Option (Fin k)) := (univ.filter fun x => r x≠none).card

noncomputable def rainbowNumber (k : ℕ) :=
  sInf {n | ∃ r : V → Option (Fin k), Rainbow G r ∧ weight r=n}
def Indep {W : Type*} (H : SimpleGraph W) (S : Finset W) := ∀ x∈S, ∀ y∈S, ¬H.Adj x y
def LocalIndep {W : Type*} (H : SimpleGraph W) (d : ℕ) :=
  ∀ x (S : Finset W), (∀ y∈S, H.Adj x y) → Indep H S → S.card≤d
def ClawFree {W : Type*} (H : SimpleGraph W) :=
  ∀ x a b c, H.Adj x a → H.Adj x b → H.Adj x c → a≠b → a≠c → b≠c →
    H.Adj a b ∨ H.Adj a c ∨ H.Adj b c

omit [Fintype V] [DecidableRel G.Adj] in
theorem claw_iff : ClawFree G ↔ LocalIndep G 2 := by
  classical
  constructor
  · intro hc x S hs hi
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp h
    rcases hc x a b c (hs a ha) (hs b hb) (hs c hc') hab hac hbc with ab|ac|bc
    · exact hi _ ha _ hb ab
    · exact hi _ ha _ hc' ac
    · exact hi _ hb _ hc' bc
  · intro h x a b c ha hb hc hab hac hbc
    by_contra! bad
    let S : Finset V := {a,b,c}
    have hs (y : V) (hy : y∈S) : G.Adj x y := by
      rcases (by simpa [S] using hy : y=a ∨ y=b ∨ y=c) with rfl|rfl|rfl <;> assumption
    have hi : Indep G S := by
      intro y hy z hz
      have hy' : y=a ∨ y=b ∨ y=c := by simpa [S] using hy
      have hz' : z=a ∨ z=b ∨ z=c := by simpa [S] using hz
      rcases hy' with rfl|rfl|rfl <;> rcases hz' with rfl|rfl|rfl <;> first | exact G.loopless.irrefl _ | grind [SimpleGraph.adj_comm]
    have := h x S hs hi
    simp [S,hab,hac,hbc] at this

theorem extend {k d : ℕ} (hlocal : LocalIndep G d) (r : V → Option (Fin k)) (hr : Rainbow G r) :
    ∃ r' : V → Option (Fin (k+1)), Rainbow G r' ∧
        weight r' ≤ weight r+G.indepNum ∧ k*weight r' ≤ (k+d)*weight r := by
  classical
  let Z := univ.filter fun x => r x=none
  let B := univ.filter fun x => r x≠none
  let C := Z.powerset.filter (Indep G)
  have he : ∅∈C := by simp [C,Indep]
  obtain ⟨S,hs,hbest⟩ := exists_max_image C Finset.card ⟨∅,he⟩
  obtain ⟨hs0,hsI⟩ := mem_filter.mp hs
  have hz := mem_powerset.mp hs0
  have dom (x : V) (hx : x∈Z) (hn : x∉S) : ∃ y∈S, G.Adj x y := by
    by_contra! h
    have hi : Indep G (insert x S) := by
      intro a ha b hb
      by_cases ea : a=x
      · subst a; rcases mem_insert.mp hb with eq|hb
        · subst b; exact G.loopless.irrefl _
        · exact h b hb
      · have haS := (mem_insert.mp ha).resolve_left ea
        rcases mem_insert.mp hb with eq|hb
        · subst b; exact fun he => h a haS he.symm
        · exact hsI a haS b hb
    have hb := hbest (insert x S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hz),hi⟩)
    rw [card_insert_of_notMem hn] at hb; omega
  have hind : G.IsIndepSet (S : Set V) := fun _ ha _ hb _ => hsI _ ha _ hb
  have alpha := hind.card_le_indepNum
  have loc (y : V) : (S.filter (G.Adj y)).card≤d := by
    apply hlocal y
    · exact fun _ hh => (mem_filter.mp hh).2
    · exact fun _ ha _ hb => hsI _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
  have demands (x : V) (hh : x∈S) : k≤(B.filter (G.Adj x)).card := by
    choose c adj color using hr x (mem_filter.mp (hz hh)).2
    let em (i : Fin k) : ↥(B.filter (G.Adj x)) :=
      ⟨c i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simp [color]⟩,adj i⟩⟩
    have inj : Function.Injective em := by
      intro i j h
      have eq : c i=c j := congrArg Subtype.val h
      exact Option.some.inj ((color i).symm.trans ((congrArg r eq).trans (color j)))
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective em inj
  have sumswap : ∑ x∈S, (B.filter (G.Adj x)).card = ∑ y∈B, (S.filter (G.Adj y)).card := by
    calc _ = ∑ x∈S, ∑ y∈B, if G.Adj x y then 1 else 0 := by simp only [sum_boole,Nat.cast_id]
         _ = ∑ y∈B, ∑ x∈S, if G.Adj x y then 1 else 0 := sum_comm
         _ = _ := by
           apply sum_congr rfl; intro y _
           have eq : (fun x => if G.Adj x y then 1 else 0) = (fun x => if G.Adj y x then 1 else 0) := by
             funext x; by_cases h : G.Adj x y
             · simp [h,h.symm]
             · have hn : ¬G.Adj y x := fun he => h he.symm
               simp [h,hn]
           simp_rw [show (∑ x∈S, if G.Adj x y then 1 else 0) = ∑ x∈S, if G.Adj y x then 1 else 0 from congrArg (fun f : V → ℕ => ∑ x∈S, f x) eq]
           simp
  have budget : k*S.card ≤ d*B.card := by
    calc _ = ∑ _x∈S, k := by simp [Nat.mul_comm]
         _ ≤ ∑ x∈S, (B.filter (G.Adj x)).card := sum_le_sum demands
         _ = _ := sumswap
         _ ≤ ∑ _y∈B, d := sum_le_sum fun y _ => loc y
         _ = _ := by simp [Nat.mul_comm]
  let r' (x : V) : Option (Fin (k+1)) := if x∈S then some (Fin.last k) else (r x).map Fin.castSucc
  have keep {y : V} {i : Fin k} (h : r y=some i) : r' y=some i.castSucc := by
    have hn : y∉S := fun hh => by have h0 := (mem_filter.mp (hz hh)).2; rw [h] at h0; contradiction
    simp [r',hn,h]
  have hr' : Rainbow G r' := by
    intro x h i
    have hn : x∉S := fun hh => by simp [r',hh] at h
    have h0 : r x=none := by cases he : r x with
                              | none => rfl
                              | some j => simp [keep he] at h
    cases i using Fin.lastCases with
    | last => obtain ⟨y,hy,he⟩ := dom x (mem_filter.mpr ⟨mem_univ _,h0⟩) hn
              exact ⟨y,he,by simp [r',hy]⟩
    | cast j => obtain ⟨y,hy,hc⟩ := hr x h0 j
                exact ⟨y,hy,keep hc⟩
  have sub : (univ.filter fun x => r' x≠none) ⊆ B∪S := by
    intro x hh
    by_cases h : x∈S
    · exact mem_union_right _ h
    · apply mem_union_left; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      intro h0; exact (mem_filter.mp hh).2 (by simp [r',h,h0])
  have wt : weight r' ≤ B.card+S.card := (card_le_card sub).trans (card_union_le ..)
  change k*S.card ≤ d*weight r at budget
  change weight r' ≤ weight r+S.card at wt
  refine ⟨r',hr',by omega,?_⟩
  calc _ ≤ k*(weight r+S.card) := Nat.mul_le_mul_left _ wt
       _ ≤ _ := by rw [Nat.mul_add,Nat.add_mul]; omega

omit [DecidableRel G.Adj] in
private theorem exists_min (k : ℕ) : ∃ r : V → Option (Fin k), Rainbow G r ∧ weight r=rainbowNumber G k := by
  have h : ∃ r : V → Option (Fin k), Rainbow G r := by
    cases k with
    | zero => exact ⟨fun _ => none,fun _ _ i => i.elim0⟩
    | succ k => exact ⟨fun _ => some 0,by simp [Rainbow]⟩
  obtain ⟨r,hr⟩ := h
  exact Nat.sInf_mem (s:={n | ∃ r : V → Option (Fin k), Rainbow G r ∧ weight r=n}) ⟨_,r,hr,rfl⟩

theorem one_more {k d : ℕ} (hlocal : LocalIndep G d) :
    k*rainbowNumber G (k+1) ≤ (k+d)*rainbowNumber G k ∧
    rainbowNumber G (k+1) ≤ rainbowNumber G k+G.indepNum := by
  obtain ⟨r,hr,hw⟩ := exists_min G k
  obtain ⟨r',hr',a,b⟩ := extend G hlocal r hr
  have h : rainbowNumber G (k+1) ≤ weight r' := Nat.sInf_le (s:={n |
    ∃ r : V → Option (Fin (k+1)), Rainbow G r ∧ weight r=n}) ⟨r',hr',rfl⟩
  rw [←hw]; exact ⟨(Nat.mul_le_mul_left _ h).trans b,h.trans a⟩

theorem normalized_937 (hc : ClawFree G) : rainbowNumber G 3 ≤ 2*rainbowNumber G 2 := by
  have := (one_more G (k:=2) ((claw_iff G).mp hc)).1
  change 2*rainbowNumber G 3 ≤ 4*rainbowNumber G 2 at this
  omega

theorem independence_bound (k : ℕ) : rainbowNumber G k ≤ k*G.indepNum := by
  induction k with
  | zero =>
    have h : Rainbow G (fun _ => (none : Option (Fin 0))) := fun _ _ i => i.elim0
    have := Nat.sInf_le (s:={n | ∃ r : V → Option (Fin 0), Rainbow G r ∧ weight r=n})
      ⟨_,h,show weight (fun _ : V => (none : Option (Fin 0)))=0 by simp [weight]⟩
    simpa [rainbowNumber] using this
  | succ k ih =>
    have hlocal : LocalIndep G (Fintype.card V) := fun _ S _ _ => card_le_univ S
    exact (one_more G (k:=k) hlocal).2.trans (by rw [Nat.succ_mul];omega)

theorem normalized_1145 : rainbowNumber G 3 ≤ 3*G.indepNum := independence_bound G 3
/-- A concrete connected sharpness example: the four-cycle, drawn as K₂,₂. -/
def square : SimpleGraph (Fin 4) where
  Adj x y := x.val%2≠y.val%2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => fun h => h rfl⟩
instance : DecidableRel square.Adj := fun x y => inferInstanceAs (Decidable (x.val%2≠y.val%2))
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192

theorem square_sharp : square.Connected ∧ ClawFree square ∧
    rainbowNumber square 2=2 ∧ rainbowNumber square 3=4 := by
  have hc : ClawFree square := by unfold ClawFree; decide
  have connected : square.Connected := by
    refine (square.connected_iff_exists_forall_reachable).mpr ⟨0,?_⟩
    intro w; fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact (show square.Adj 0 1 by decide).reachable
    · exact (show square.Adj 0 1 by decide).reachable.trans (show square.Adj 1 2 by decide).reachable
    · exact (show square.Adj 0 3 by decide).reachable
  let r : Fin 4 → Option (Fin 2) := fun x => if x=0 then some 0 else if x=2 then some 1 else none
  have hr : Rainbow square r := by unfold Rainbow; dsimp [r]; decide
  have u₂ : rainbowNumber square 2 ≤ 2 := Nat.sInf_le (s:={n | ∃ r : Fin 4 → Option (Fin 2),
    Rainbow square r ∧ weight r=n}) ⟨r,hr,by dsimp only [r]; decide⟩
  have min_three : ∀ r : Fin 4 → Option (Fin 3), Rainbow square r → weight r=4 := by unfold Rainbow; decide
  obtain ⟨r',hr',hw⟩ := exists_min square 3
  have h₃ : rainbowNumber square 3=4 := hw.symm.trans (min_three r' hr')
  have l₂ := normalized_937 square hc
  exact ⟨connected,hc,by omega,h₃⟩

#print axioms one_more
#print axioms normalized_937
#print axioms independence_bound
#print axioms normalized_1145
#print axioms square_sharp
end RainbowExtension
