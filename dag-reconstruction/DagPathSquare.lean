import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WellFounded
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

namespace DagPathSquare

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

def Forward (G : Graph n) := ∀ i j, G i j = true → i < j

def Tight (G : Graph n) := ∀ i j : Fin n, j.val = i.val + 1 → G i j = true

def card (G : Graph (n + 1)) (p : Fin (n + 1)) : Graph n :=
  fun i j => G (p.succAbove i) (p.succAbove j)

def Iso (G H : Graph n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j, G i j = H (σ i) (σ j)

def SameDeck (G H : Graph (n + 1)) : Prop :=
  ∃ τ : Equiv.Perm (Fin (n + 1)), ∀ p, Iso (card G p) (card H (τ p))

theorem iso_eq_of_tight {G H : Graph (n + 1)} (hg : Tight G) (hh : Forward H)
    (h : Iso G H) : G = H := by
  obtain ⟨σ, hσ⟩ := h
  have hs : StrictMono σ := (Fin.strictMono_iff_lt_succ (f := σ)).mpr fun i =>
    hh _ _ ((hσ i.castSucc i.succ).symm.trans (hg _ _ rfl))
  have hid : (σ : Fin (n + 1) → Fin (n + 1)) = id := hs.eq_id
  exact funext fun i => funext fun j => by simpa only [hid, id_eq] using hσ i j

theorem forward_card {G : Graph (n + 1)} (h : Forward G) (p : Fin (n + 1)) :
    Forward (card G p) := by
  intro i j hij
  by_contra hn
  exact (not_lt_of_ge ((Fin.strictMono_succAbove p).monotone (le_of_not_gt hn)))
    (h _ _ hij)

def PathSquare (G : Graph n) :=
  ∀ i j : Fin n, i < j → j.val ≤ i.val + 2 → G i j = true

theorem tight_card {G : Graph (n+1)} (h : PathSquare G) (p : Fin (n+1)) :
    Tight (card G p) := by
  intro i j hij
  apply h _ _ ((Fin.strictMono_succAbove p) (show i < j by
    change i.val < j.val
    omega))
  by_cases hi : i.castSucc < p <;> by_cases hj : j.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ hi, Fin.succAbove_of_castSucc_lt _ _ hj]
    simpa only [Fin.val_castSucc] using (show j.val ≤ i.val+2 by omega)
  · rw [Fin.succAbove_of_castSucc_lt _ _ hi, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hj)]
    simpa only [Fin.val_castSucc, Fin.val_succ] using (show j.val+1 ≤ i.val+2 by omega)
  · have hi' : p.val ≤ i.val := le_of_not_gt hi
    have hj' : j.val < p.val := hj
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi),
      Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hj)]
    simpa only [Fin.val_succ] using (show j.val+1 ≤ i.val+1+2 by omega)

theorem tight_of_cards {G : Graph (n + 1)} (hn : 2 ≤ n)
    (h : ∀ p, Tight (card G p)) : Tight G := by
  intro i j hij
  by_cases hj : j = Fin.last n
  · have hi : i ≠ 0 := by
      intro hz
      have eq : j.val = n := congrArg Fin.val hj
      have ez : i.val = 0 := congrArg Fin.val hz
      omega
    have hj0 : j ≠ 0 := by
      intro hz
      have ez : j.val = 0 := congrArg Fin.val hz
      omega
    have ht := h 0 (i.pred hi) (j.pred hj0) (by
      have a := congrArg Fin.val (Fin.succ_pred i hi)
      have b := congrArg Fin.val (Fin.succ_pred j hj0)
      simp only [Fin.val_succ] at a b
      omega)
    simpa only [card, Fin.succAbove_zero, Fin.succ_pred] using ht
  · have hi : i ≠ Fin.last n := by
      intro he
      have hn' : i.val = n := congrArg Fin.val he
      have hj' := j.isLt
      omega
    have ht := h (Fin.last n) (i.castPred hi) (j.castPred hj) (by
      have a := congrArg Fin.val (Fin.castSucc_castPred i hi)
      have b := congrArg Fin.val (Fin.castSucc_castPred j hj)
      simp only [Fin.val_castSucc] at a b
      omega)
    simpa only [card, Fin.succAbove_last, Fin.castSucc_castPred] using ht

def wt (b : Bool) : ℕ := if b then 1 else 0

theorem wt_inj : Function.Injective wt := by decide

theorem ordered_reconstruct_agree {G H : Graph (n + 1)}
    (gf : Forward G) (hf : Forward H)
    (agree : ∀ a b : Fin (n+1), b.val = a.val+1 → G a b = H a b)
    (deck : ∃ π : Equiv.Perm (Fin (n + 1)), ∀ p, card G p = card H (π p)) : G = H := by
  obtain ⟨π, hπ⟩ := deck
  have sumeq (u v : Fin n) :
      ∑ p : Fin (n+1), wt (card G p u v) = ∑ p : Fin (n+1), wt (card H p u v) := by
    calc
      _ = ∑ p : Fin (n+1), wt (card H (π p) u v) :=
        Finset.sum_congr rfl (fun p _ => by rw [hπ p])
      _ = _ := Equiv.sum_comp π (fun p => wt (card H p u v))
  have aux (d : ℕ) (a b : Fin (n+1)) (ab : a < b) (hd : b.val - a.val = d) :
      G a b = H a b := by
    induction d using Nat.strong_induction_on generalizing a b with
    | h d ih =>
      have ab' : a.val < b.val := ab
      by_cases hadj : b.val = a.val + 1
      · exact agree _ _ hadj
      have haLast : a ≠ Fin.last n := by
        intro hz
        have z : a.val = n := congrArg Fin.val hz
        have bL := b.isLt
        omega
      have hb0 : b ≠ 0 := by
        intro hz
        have z : b.val = 0 := congrArg Fin.val hz
        omega
      let u := a.castPred haLast
      let v := b.pred hb0
      have ha : u.castSucc = a := Fin.castSucc_castPred _ _
      have hb : v.succ = b := Fin.succ_pred _ _
      have hu : u.val = a.val := congrArg Fin.val ha
      have hv : v.val + 1 = b.val := congrArg Fin.val hb
      have uv : u < v := by
        change u.val < v.val
        omega
      have sides (p : Fin (n+1)) :
          (card G p u v = G a b ∧ card H p u v = H a b) ∨
            card G p u v = card H p u v := by
        by_cases hp : p ≤ u.castSucc
        · right
          have hpv : p ≤ v.castSucc := hp.trans
            (Fin.castSucc_le_castSucc_iff.mpr uv.le)
          simp only [card, Fin.succAbove_of_le_castSucc _ _ hp,
            Fin.succAbove_of_le_castSucc _ _ hpv]
          apply ih (v.succ.val - u.succ.val) (by simp only [Fin.val_succ]; omega)
          · exact Fin.succ_lt_succ_iff.mpr uv
          · rfl
        · have hup : u.castSucc < p := lt_of_not_ge hp
          by_cases hpv : v.castSucc < p
          · right
            simp only [card, Fin.succAbove_of_castSucc_lt _ _ hup,
              Fin.succAbove_of_castSucc_lt _ _ hpv]
            apply ih (v.castSucc.val - u.castSucc.val) (by simp only [Fin.val_castSucc]; omega)
            · exact Fin.castSucc_lt_castSucc_iff.mpr uv
            · rfl
          · left
            simp only [card, Fin.succAbove_of_castSucc_lt _ _ hup,
              Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hpv), ha, hb, and_self]
      let mid : Fin (n+1) := u.succ
      have hm1 : u.castSucc < mid := Fin.castSucc_lt_succ
      have hm2 : mid ≤ v.castSucc := Fin.succ_le_castSucc_iff.mpr uv
      have hmG : card G mid u v = G a b := by
        simp only [card, Fin.succAbove_of_castSucc_lt _ _ hm1,
          Fin.succAbove_of_le_castSucc _ _ hm2, ha, hb]
      have hmH : card H mid u v = H a b := by
        simp only [card, Fin.succAbove_of_castSucc_lt _ _ hm1,
          Fin.succAbove_of_le_castSucc _ _ hm2, ha, hb]
      apply wt_inj
      apply le_antisymm
      · by_contra hh
        have ha' : wt (H a b) < wt (G a b) := lt_of_not_ge hh
        have he := Finset.sum_lt_sum (s := univ)
          (f := fun p : Fin (n+1) => wt (card H p u v))
          (g := fun p : Fin (n+1) => wt (card G p u v))
          (fun p _ => by
            rcases sides p with ⟨hg, hh⟩ | e
            · rw [hg, hh]; exact ha'.le
            · rw [e])
          ⟨mid, mem_univ _, by rwa [hmG, hmH]⟩
        exact (ne_of_lt he) (sumeq u v).symm
      · by_contra hh
        have ha' : wt (G a b) < wt (H a b) := lt_of_not_ge hh
        have he := Finset.sum_lt_sum (s := univ)
          (f := fun p : Fin (n+1) => wt (card G p u v))
          (g := fun p : Fin (n+1) => wt (card H p u v))
          (fun p _ => by
            rcases sides p with ⟨hg, hh⟩ | e
            · rw [hg, hh]; exact ha'.le
            · rw [e])
          ⟨mid, mem_univ _, by rwa [hmG, hmH]⟩
        exact (ne_of_lt he) (sumeq u v)
  funext a b
  by_cases ab : a < b
  · exact aux _ _ _ ab rfl
  · have fG : G a b = false := Bool.eq_false_iff.mpr (fun h => ab (gf _ _ h))
    have fH : H a b = false := Bool.eq_false_iff.mpr (fun h => ab (hf _ _ h))
    exact fG.trans fH.symm

theorem ordered_reconstruct {G H : Graph (n+1)}
    (gf : Forward G) (hf : Forward H) (gt : Tight G) (ht : Tight H)
    (deck : ∃ π : Equiv.Perm (Fin (n+1)), ∀ p, card G p = card H (π p)) :
    G = H :=
  ordered_reconstruct_agree gf hf (fun a b h => (gt a b h).trans (ht a b h).symm) deck

/-- Any forward graph containing the square of its spanning directed path is uniquely
recovered among forward graphs from its multiset of vertex-deleted isomorphism types. -/
theorem reconstruct {G H : Graph (n+1)} (hn : 2 ≤ n)
    (gF : Forward G) (hF : Forward H) (gS : PathSquare G) (d : SameDeck G H) :
    G = H := by
  obtain ⟨π, hπ⟩ := d
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
  have he p : card G p = card H (π p) :=
    iso_eq_of_tight (tight_card gS p) (forward_card hF (π p)) (hπ p)
  have hH (p : Fin (k+1+1)) : Tight (card H p) := by
    obtain ⟨q, rfl⟩ := π.surjective p
    rw [← he q]
    exact tight_card gS q
  exact ordered_reconstruct gF hF (fun i j h => gS i j (by
    change i.val < j.val; omega) (by omega)) (tight_of_cards hn hH) ⟨π, he⟩

#print axioms reconstruct

def rename (G : Graph n) (σ : Equiv.Perm (Fin n)) : Graph n :=
  fun i j => G (σ i) (σ j)

theorem wf_of_forward {G : Graph n} (h : Forward G) :
    WellFounded (fun i j => G i j = true) := wellFounded_lt.mono h

theorem card_wf {G : Graph (n+1)} (h : WellFounded (fun i j => G i j = true))
    (p : Fin (n+1)) : WellFounded (fun i j => card G p i j = true) :=
  InvImage.wf p.succAbove h

theorem wf_of_iso {G H : Graph n}
    (h : WellFounded (fun i j => G i j = true)) (hi : Iso G H) :
    WellFounded (fun i j => H i j = true) := by
  obtain ⟨σ, e⟩ := hi
  refine (InvImage.wf σ.symm h).mono (fun i j hij => ?_)
  simp only [InvImage, e (σ.symm i) (σ.symm j), Equiv.apply_symm_apply, hij]

/-- A finite well-founded Boolean relation admits a forward numbering. -/
theorem topological_numbering {n : ℕ} (G : Graph n)
    (h : WellFounded (fun i j => G i j = true)) :
    ∃ σ : Equiv.Perm (Fin n), Forward (rename G σ) := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨p, -, hp⟩ := h.has_min Set.univ (Set.univ_nonempty (α := Fin (n+1)))
    obtain ⟨σ, hσ⟩ := ih (card G p) (card_wf h p)
    let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' 0).trans
      ((Equiv.optionCongr σ).trans (finSuccEquiv' p).symm)
    have t0 : τ 0 = p := by simp [τ, finSuccEquiv'_zero]
    have ts (i : Fin n) : τ i.succ = p.succAbove (σ i) := by
      simp [τ, finSuccEquiv'_zero]
    refine ⟨τ, ?_⟩
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp only [rename, t0]; exact fun h => (hp p (Set.mem_univ _) h).elim
      | succ j => exact fun _ => j.succ_pos
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        simp only [rename, t0]
        exact fun h => (hp _ (Set.mem_univ _) h).elim
      | succ j =>
        simp only [rename, ts]
        exact fun h => Fin.succ_lt_succ_iff.mpr (hσ _ _ h)

theorem wf_of_cards_and_fork {G : Graph (n+1)}
    (hn : 1 ≤ n) (cards : ∀ p : Fin (n+1), WellFounded (fun i j => card G p i j = true))
    (fork : ∃ a b c, a ≠ b ∧ G a c = true ∧ G b c = true) :
    WellFounded (fun i j => G i j = true) := by
  classical
  have minAway (p : Fin (n+1)) (s : Set (Fin (n+1))) (hs : s.Nonempty) (hp : p ∉ s) :
      ∃ v ∈ s, ∀ a ∈ s, G a v ≠ true := by
    obtain ⟨x, hx⟩ := hs
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (show x ≠ p from fun h => hp (h ▸ hx))
    obtain ⟨j, hj, hm⟩ := (cards p).has_min {j | p.succAbove j ∈ s}
      ⟨i, by simpa only [Set.mem_ofPred_eq, hi] using hx⟩
    refine ⟨p.succAbove j, hj, ?_⟩
    intro a ha
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (show a ≠ p from fun h => hp (h ▸ ha))
    exact hm k ha
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro s hs
  by_cases hp : ∃ p, p ∉ s
  · obtain ⟨p, hp⟩ := hp
    exact minAway p s hs hp
  have hu (a : Fin (n+1)) : a ∈ s := by by_contra h; exact hp ⟨a, h⟩
  by_contra hw
  have incoming (a : Fin (n+1)) : ∃ b, G b a = true := by
    by_contra ho
    exact hw ⟨a, hu a, fun b _ h => ho ⟨b, h⟩⟩
  have privateIncoming (p : Fin (n+1)) :
      ∃ q, q ≠ p ∧ G p q = true ∧ (∀ a, G a q = true → a = p) := by
    obtain ⟨q, hq, hm⟩ := minAway p {v | v ≠ p} ⟨p.succAbove ⟨0, hn⟩, p.succAbove_ne _⟩
      (by simp)
    have only (a : Fin (n+1)) (h : G a q = true) : a = p := by
      by_contra hne
      exact hm a hne h
    obtain ⟨a, ha⟩ := incoming q
    exact ⟨q, hq, (only a ha) ▸ ha, only⟩
  choose q hqp hqArc hqOnly using privateIncoming
  have hqi : Function.Injective q := by
    intro p r hp
    exact hqOnly r p (hp ▸ hqArc p)
  obtain ⟨a,b,c,hab,hac,hbc⟩ := fork
  obtain ⟨p,rfl⟩ := Finite.surjective_of_injective hqi c
  exact hab ((hqOnly p a hac).trans (hqOnly p b hbc).symm)

def inducedPerm (σ : Equiv.Perm (Fin (n + 1))) (p : Fin (n+1)) :
    Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv p).trans
    ((σ.subtypeEquiv (p := fun x => x ≠ p) (q := fun x => x ≠ σ p) (fun _ => σ.injective.ne_iff.symm)).trans
      (finSuccAboveEquiv (σ p)).symm)

theorem inducedPerm_apply (σ : Equiv.Perm (Fin (n+1))) (p : Fin (n+1)) (i : Fin n) :
    (σ p).succAbove (inducedPerm σ p i) = σ (p.succAbove i) := by
  exact congrArg Subtype.val ((finSuccAboveEquiv (σ p)).apply_symm_apply
    (σ.subtypeEquiv (p := fun x => x ≠ p) (q := fun x => x ≠ σ p) (fun _ => σ.injective.ne_iff.symm) (finSuccAboveEquiv p i)))

theorem deck_rename_right {G H : Graph (n+1)} (σ : Equiv.Perm (Fin (n+1)))
    (d : SameDeck G H) : SameDeck G (rename H σ) := by
  obtain ⟨π, hπ⟩ := d
  refine ⟨π.trans σ.symm, fun p => ?_⟩
  obtain ⟨ρ,hρ⟩ := hπ p
  let v := σ.symm (π p)
  have hv : σ v = π p := σ.apply_symm_apply _
  let e := inducedPerm σ v
  refine ⟨ρ.trans e.symm, fun i j => ?_⟩
  rw [hρ i j]
  simp only [card, rename, Equiv.trans_apply]
  have eq (k : Fin n) : σ (v.succAbove (e.symm k)) = (π p).succAbove k := by
    rw [← inducedPerm_apply σ v (e.symm k), show inducedPerm σ v = e from rfl,
      e.apply_symm_apply, hv]
  exact congrArg₂ H (eq _).symm (eq _).symm

/-- The other graph need not be assumed acyclic. For order at least four, the shortcut
in an endpoint card rules out any cyclic graph sharing this deletion deck. -/
theorem reconstruct_unordered {G H : Graph (n+1)} (hn : 3 ≤ n)
    (gF : Forward G) (gS : PathSquare G) (d : SameDeck G H) : Iso G H := by
  obtain ⟨π,hπ⟩ := d
  have hW (p : Fin (n+1)) : WellFounded (fun i j => card H p i j = true) := by
    obtain ⟨q,rfl⟩ := π.surjective p
    exact wf_of_iso (card_wf (wf_of_forward gF) q) (hπ q)
  let l := Fin.last n
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have ga : card G l a c = true := by
    simp only [card, l, Fin.succAbove_last]
    exact gS _ _ (by change 0 < 2; decide) (by change 2 ≤ 0 + 2; decide)
  have gb : card G l b c = true := by
    simp only [card, l, Fin.succAbove_last]
    exact gS _ _ (by change 1 < 2; decide) (by change 2 ≤ 1 + 2; decide)
  obtain ⟨ρ,hρ⟩ := hπ l
  have hafork : ∃ x y z, x ≠ y ∧ H x z = true ∧ H y z = true := by
    refine ⟨(π l).succAbove (ρ a), (π l).succAbove (ρ b), (π l).succAbove (ρ c),
      fun he => ?_, (hρ a c).symm.trans ga, (hρ b c).symm.trans gb⟩
    have e := ρ.injective (Fin.succAbove_right_injective he)
    have bad : 0 = 1 := congrArg Fin.val e
    omega
  obtain ⟨σ, hF⟩ := topological_numbering H
    (wf_of_cards_and_fork (by omega) hW hafork)
  have eq := reconstruct (show 2 ≤ n by omega) gF hF gS (deck_rename_right σ ⟨π,hπ⟩)
  refine ⟨σ, fun i j => ?_⟩
  exact congrFun (congrFun eq i) j

#print axioms reconstruct_unordered

/-- The square-path condition is precisely that every card retain the spanning path
in its inherited order. -/
theorem pathSquare_iff_tight_cards {G : Graph (n+1)} (hn : 2 ≤ n) :
    PathSquare G ↔ ∀ p, Tight (card G p) := by
  refine ⟨fun h p => tight_card h p, fun h i j hij hj => ?_⟩
  have hij' : i.val < j.val := hij
  by_cases a : j.val = i.val + 1
  · exact tight_of_cards hn h _ _ a
  have b : j.val = i.val + 2 := by omega
  let p : Fin (n+1) := ⟨i.val+1, by have := j.isLt; omega⟩
  let r : Fin n := ⟨i.val, by have := j.isLt; omega⟩
  let s : Fin n := ⟨i.val+1, by have := j.isLt; omega⟩
  have ar : p.succAbove r = i := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < i.val+1; omega)]
    rfl
  have bs : p.succAbove s = j := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val+1 ≤ i.val+1; omega)]
    exact Fin.ext b.symm
  simpa only [card, ar, bs] using h p r s rfl

theorem iso_symm_dag {G H : Graph n} (e : Iso G H) : Iso H G := by
  obtain ⟨σ,h⟩ := e
  exact ⟨σ.symm, fun i j => by simpa only [Equiv.apply_symm_apply] using
    (h (σ.symm i) (σ.symm j)).symm⟩

theorem deck_symm_dag {G H : Graph (n+1)} (d : SameDeck G H) : SameDeck H G := by
  obtain ⟨π,h⟩ := d
  exact ⟨π.symm, fun p => by simpa only [Equiv.apply_symm_apply] using
    (iso_symm_dag (h (π.symm p)))⟩

/-- A directed graph with at least four vertices and a forward numbering containing
all one- and two-step path arcs is then determined from its unlabeled deletion deck.
There are no assumptions on the comparison graph. -/
theorem reconstruct_from_pathSquare {G H : Graph (n+1)} (hn : 3 ≤ n)
    (h : ∃ σ : Equiv.Perm (Fin (n+1)), Forward (rename G σ) ∧ PathSquare (rename G σ))
    (d : SameDeck G H) : Iso G H := by
  obtain ⟨σ,gF,gP⟩ := h
  have dm := deck_symm_dag (deck_rename_right σ (deck_symm_dag d))
  obtain ⟨τ,hτ⟩ := reconstruct_unordered hn gF gP dm
  exact ⟨σ.symm.trans τ, fun i j => by
    simpa only [rename, Equiv.apply_symm_apply, Equiv.trans_apply] using
      hτ (σ.symm i) (σ.symm j)⟩

#print axioms reconstruct_from_pathSquare
end DagPathSquare
