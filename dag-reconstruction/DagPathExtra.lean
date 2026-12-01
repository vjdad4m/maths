import DagPathSquare
import Mathlib.Logic.Relation

open scoped BigOperators

namespace DagPathExtra
open DagPathSquare

theorem reconstruct_from_selected_cards {G H : Graph (n + 1)}
    (gf : Forward G) (hf : Forward H)
    (s : Finset (Fin (n+1))) (π : Equiv.Perm (Fin (n+1)))
    (sameSelection : s.map π.toEmbedding = s)
    (hπ : ∀ p ∈ s, card G p = card H (π p))
    (sameOutside : ∀ a b : Fin (n+1), a < b →
      (¬ ∃ p ∈ s, a < p ∧ p < b) → G a b = H a b) : G = H := by
  classical
  have sumeq (u v : Fin n) :
      ∑ p ∈ s, wt (card G p u v) = ∑ p ∈ s, wt (card H p u v) := by
    calc
      _ = ∑ p ∈ s, wt (card H (π p) u v) :=
        Finset.sum_congr rfl (fun p hp => by rw [hπ p hp])
      _ = _ := (Finset.sum_map s π.toEmbedding (fun p => wt (card H p u v))).symm.trans
        (congrArg (fun t => ∑ p ∈ t, wt (card H p u v)) sameSelection)
  have aux (d : ℕ) (a b : Fin (n+1)) (ab : a < b) (hd : b.val - a.val = d) :
      G a b = H a b := by
    induction d using Nat.strong_induction_on generalizing a b with
    | h d ih =>
      have ab' : a.val < b.val := ab
      by_cases hmid : ¬ ∃ p ∈ s, a < p ∧ p < b
      · exact sameOutside _ _ ab hmid
      obtain ⟨mid, hms, hmleft, hmright⟩ := not_not.mp hmid
      have ml : a.val < mid.val := hmleft
      have mr : mid.val < b.val := hmright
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
      have hm1 : u.castSucc < mid := by rwa [ha]
      have hm2 : mid ≤ v.castSucc := by
        change mid.val ≤ v.val
        omega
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
        have he := Finset.sum_lt_sum (s := s)
          (f := fun p : Fin (n+1) => wt (card H p u v))
          (g := fun p : Fin (n+1) => wt (card G p u v))
          (fun p _ => by
            rcases sides p with ⟨hg, hh⟩ | e
            · rw [hg, hh]; exact ha'.le
            · rw [e])
          ⟨mid, hms, by rwa [hmG, hmH]⟩
        exact (ne_of_lt he) (sumeq u v).symm
      · by_contra hh
        have ha' : wt (G a b) < wt (H a b) := lt_of_not_ge hh
        have he := Finset.sum_lt_sum (s := s)
          (f := fun p : Fin (n+1) => wt (card G p u v))
          (g := fun p : Fin (n+1) => wt (card H p u v))
          (fun p _ => by
            rcases sides p with ⟨hg, hh⟩ | e
            · rw [hg, hh]; exact ha'.le
            · rw [e])
          ⟨mid, hms, by rwa [hmG, hmH]⟩
        exact (ne_of_lt he) (sumeq u v)
  funext a b
  by_cases ab : a < b
  · exact aux _ _ _ ab rfl
  · have fG : G a b = false := Bool.eq_false_iff.mpr (fun h => ab (gf _ _ h))
    have fH : H a b = false := Bool.eq_false_iff.mpr (fun h => ab (hf _ _ h))
    exact fG.trans fH.symm

#print axioms reconstruct_from_selected_cards

def Reach (G : Graph n) : Fin n → Fin n → Prop :=
  Relation.TransGen (fun i j => G i j = true)

theorem reach_mono (G : Graph n) (r : Fin n → Fin n → Prop) (tr : ∀ {a b c}, r a b → r b c → r a c)
    (h : ∀ i j, G i j = true → r i j) :
    ∀ {i j}, Reach G i j → r i j := by
  intro i j p
  induction p with
  | single e => exact h _ _ e
  | tail _ e ih => exact tr ih (h _ _ e)

theorem iso_preserves_reach_order {G H : Graph n} (hF : Forward H)
    (σ : Equiv.Perm (Fin n)) (e : ∀ i j, G i j = H (σ i) (σ j))
    {i j : Fin n} (p : Reach G i j) : σ i < σ j :=
  reach_mono G (fun a b => σ a < σ b) (fun x y => lt_trans x y)
    (fun a b h => hF _ _ ((e a b).symm.trans h)) p

set_option linter.unusedSimpArgs false in
theorem swap_preserves_nonexceptional {a b i j : Fin n}
    (ab : b.val = a.val+1) (ij : i < j) (hex : ¬ (i = a ∧ j = b)) :
    Equiv.swap a b i < Equiv.swap a b j ∧
      ¬ (Equiv.swap a b i = a ∧ Equiv.swap a b j = b) := by
  have ne : a ≠ b := fun h => by have x := congrArg Fin.val h; omega
  have ne' : b ≠ a := Ne.symm ne
  by_cases ia : i = a <;> by_cases ib : i = b <;>
    by_cases ja : j = a <;> by_cases jb : j = b <;>
    simp only [Equiv.swap_apply_def,ia,ib,ja,jb,ne,ne',if_pos,if_neg,ite_false,ite_true] <;>
    simp only [Fin.ext_iff,Fin.lt_def] at * <;> (constructor <;> first | decide | omega)

theorem bad_card_gap {G H : Graph (n+1)} {a b : Fin (n+1)}
    (gF : Forward G) (hF : Forward H) (ab : b.val = a.val+1) (gap : G a b = false)
    (others : ∀ i j : Fin (n+1), i < j → ¬ (i = a ∧ j = b) → Reach G i j)
    (iso : Iso G H) : H a b = false := by
  obtain ⟨σ,hσ⟩ := iso
  have compare {i j : Fin (n+1)} (p : Reach G i j) := iso_preserves_reach_order hF σ hσ p
  have ne : a ≠ b := by
    intro h
    have e := congrArg Fin.val h
    omega
  have hneq : σ a ≠ σ b := σ.injective.ne ne
  rcases lt_or_gt_of_ne hneq with right | wrong
  · have mono : StrictMono σ := by
      intro i j ij
      by_cases e : i = a ∧ j = b
      · rcases e with ⟨rfl,rfl⟩
        exact right
      · exact compare (others _ _ ij e)
    have hid := mono.eq_id
    have he := hσ a b
    simp only [hid,id_eq] at he
    exact he.symm.trans gap
  · let σ' := (Equiv.swap a b).trans σ
    have mono : StrictMono σ' := by
      intro i j ij
      by_cases e : i = a ∧ j = b
      · rcases e with ⟨rfl,rfl⟩
        simpa only [σ', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          using wrong
      · obtain ⟨lt,neq⟩ := swap_preserves_nonexceptional ab ij e
        exact compare (others _ _ lt neq)
    have hid := mono.eq_id
    have ha := congrFun hid a
    have hb := congrFun hid b
    simp only [σ', Equiv.trans_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right,id_eq] at ha hb
    have he := hσ b a
    rw [ha,hb] at he
    have gf : G b a = false := Bool.eq_false_iff.mpr fun e =>
      (show ¬ b < a by change ¬ b.val < a.val; omega) (gF b a e)
    exact he.symm.trans gf

theorem bad_index_if_tight {G : Graph (n+1)} (gt : Tight G) (p : Fin (n+1))
    {a b : Fin n} (ab : b.val = a.val+1) (h : card G p a b = false) :
    p.val = a.val+1 := by
  by_cases h₁ : p ≤ a.castSucc
  · have h₂ : p ≤ b.castSucc := h₁.trans (by change a.val ≤ b.val; omega)
    have t : card G p a b = true := by
      unfold card
      rw [Fin.succAbove_of_le_castSucc _ _ h₁, Fin.succAbove_of_le_castSucc _ _ h₂]
      exact gt _ _ (by simp only [Fin.val_succ]; omega)
    simp [h] at t
  · by_cases h₂ : b.castSucc < p
    · have t : card G p a b = true := by
        unfold card
        rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge h₁),
          Fin.succAbove_of_castSucc_lt _ _ h₂]
        exact gt _ _ ab
      simp [h] at t
    · change ¬ p.val ≤ a.val at h₁
      change ¬ b.val < p.val at h₂
      omega

theorem nonadjacent_deletion_preserves_gap {G : Graph (n+1)}
    {a b p : Fin (n+1)} (ab : b.val = a.val+1) (ha : a ≠ p) (hb : b ≠ p)
    (e : G a b = false) : ¬ Tight (card G p) := by
  intro ht
  obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq hb
  have uv : u < v := (Fin.strictMono_succAbove p).lt_iff_lt.mp (by
    rw [hu,hv]; change a.val < b.val; omega)
  have uv' : u.val < v.val := uv
  have same : v.val = u.val + 1 := by
    have hu' := congrArg Fin.val hu
    have hv' := congrArg Fin.val hv
    by_cases x : u.castSucc < p <;> by_cases y : v.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt _ _ x] at hu'
      rw [Fin.succAbove_of_castSucc_lt _ _ y] at hv'
      simp only [Fin.val_castSucc] at hu' hv'
      omega
    · rw [Fin.succAbove_of_castSucc_lt _ _ x] at hu'
      rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt y)] at hv'
      simp only [Fin.val_castSucc,Fin.val_succ] at hu' hv'
      omega
    · change ¬ u.val < p.val at x
      change v.val < p.val at y
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt x)] at hu'
      rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt y)] at hv'
      simp only [Fin.val_succ] at hu' hv'
      omega
  have h := ht u v same
  simp only [card,hu,hv,e] at h
  contradiction

theorem tight_of_one_bad {G : Graph (n+1)} (hn : 3 ≤ n)
    (p : Fin (n+1)) (h : ∀ q : Fin (n+1), q ≠ p → Tight (card G q)) : Tight G := by
  classical
  intro a b ab
  by_contra hnab
  have e : G a b = false := Bool.eq_false_iff.mpr hnab
  let s : Finset (Fin (n+1)) := {a,b,p}
  have cs : s.card ≤ 3 := by
    change (insert a (insert b ({p} : Finset (Fin (n+1))))).card ≤ 3
    calc
      _ ≤ (insert b ({p} : Finset (Fin (n+1)))).card + 1 := Finset.card_insert_le ..
      _ ≤ 3 := by
        have hh := Finset.card_insert_le b ({p} : Finset (Fin (n+1)))
        rw [Finset.card_singleton] at hh
        omega
  have ne : s ≠ Finset.univ := by
    intro eq
    rw [eq, Finset.card_univ, Fintype.card_fin] at cs
    omega
  have ex : ∃ q : Fin (n+1), q ∉ s := by
    by_contra he
    exact ne (Finset.eq_univ_of_forall fun q => by by_contra hq; exact he ⟨q,hq⟩)
  obtain ⟨q,hq⟩ := ex
  have ha : a ≠ q := by
    intro eq
    subst q
    exact hq (by simp [s])
  have hb : b ≠ q := by
    intro eq
    subst q
    exact hq (by simp [s])
  have hp : q ≠ p := by
    intro eq
    subst q
    exact hq (by simp [s])
  exact nonadjacent_deletion_preserves_gap ab ha hb e (h q hp)

#print axioms tight_of_one_bad

/-- A single card loses the path order, but if its only incomparable pair is the
adjacent gap, the graph is still uniquely reconstructed among forward presentations. -/
theorem reconstruct_one_bad_ordered {G H : Graph (n+2)} (hn : 2 ≤ n)
    (gF : Forward G) (hF : Forward H) (gT : Tight G)
    (p : Fin (n+2)) (a b : Fin (n+1)) (ab : b.val = a.val+1)
    (gap : card G p a b = false)
    (gGood : ∀ q : Fin (n+2), q ≠ p → Tight (card G q))
    (companions : ∀ i j : Fin (n+1), i < j → ¬ (i = a ∧ j = b) → Reach (card G p) i j)
    (d : SameDeck G H) : G = H := by
  classical
  obtain ⟨π,hπ⟩ := d
  have he (q : Fin (n+2)) (hq : q ≠ p) : card G q = card H (π q) :=
    iso_eq_of_tight (gGood q hq) (forward_card hF (π q)) (hπ q)
  have hGood (q : Fin (n+2)) (hq : q ≠ π p) : Tight (card H q) := by
    obtain ⟨t,rfl⟩ := π.surjective q
    have ht : t ≠ p := fun h => hq (congrArg π h)
    rw [← he t ht]
    exact gGood t ht
  have hT := tight_of_one_bad (show 3 ≤ n+1 by omega) (π p) hGood
  have hGap' : card H (π p) a b = false :=
    bad_card_gap (forward_card gF p) (forward_card hF (π p)) ab gap companions (hπ p)
  have pval : p.val = a.val+1 := bad_index_if_tight gT p ab gap
  have πval : (π p).val = a.val+1 := bad_index_if_tight hT _ ab hGap'
  have pid : π p = p := Fin.ext (πval.trans pval.symm)
  have hGap : card H p a b = false := by rwa [pid] at hGap'
  let s : Finset (Fin (n+2)) := Finset.univ.erase p
  have mems (q : Fin (n+2)) : q ∈ s ↔ q ≠ p := by simp [s]
  have same : s.map π.toEmbedding = s := by
    ext q
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      exact (mems _).2 fun hu' => (mems _).1 hu (π.injective (hu'.trans pid.symm))
    · intro h
      obtain ⟨u,rfl⟩ := π.surjective q
      refine Finset.mem_map.mpr ⟨u,(mems _).2 ?_,rfl⟩
      intro heq
      subst u
      exact (mems _).1 h pid
  apply reconstruct_from_selected_cards gF hF s π same
    (fun q hq => he q ((mems _).1 hq))
  intro i j ij no
  have ij' : i.val < j.val := ij
  by_cases h : j.val = i.val+1
  · rw [gT _ _ h,hT _ _ h]
  let u : Fin (n+2) := ⟨i.val+1, by have := j.isLt; omega⟩
  let v : Fin (n+2) := ⟨j.val-1, by have := j.isLt; omega⟩
  have hu : u = p := by
    by_contra hne
    apply no
    exact ⟨u,(mems _).2 hne, by change i.val < i.val+1; omega,
      by change i.val+1 < j.val; omega⟩
  have hv : v = p := by
    by_contra hne
    apply no
    exact ⟨v,(mems _).2 hne, by change i.val < j.val-1; omega,
      by change j.val-1 < j.val; omega⟩
  have hu' : i.val + 1 = p.val := congrArg Fin.val hu
  have hv' : j.val - 1 = p.val := congrArg Fin.val hv
  have eqi : p.succAbove a = i := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change a.val < p.val; omega)]
    apply Fin.ext
    change a.val = i.val
    omega
  have eqj : p.succAbove b = j := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ b.val; omega)]
    apply Fin.ext
    change b.val+1 = j.val
    omega
  have gg : G i j = false := by simpa only [card,eqi,eqj] using gap
  have hg : H i j = false := by simpa only [card,eqi,eqj] using hGap
  rw [gg,hg]

/-- The same criterion determines the graph among arbitrary comparison graphs
if an incoming two-arc fork survives some deletion. -/
theorem reconstruct_one_bad {G H : Graph (n+2)} (hn : 2 ≤ n)
    (gF : Forward G) (gT : Tight G)
    (p : Fin (n+2)) (a b : Fin (n+1)) (ab : b.val = a.val+1)
    (gap : card G p a b = false)
    (gGood : ∀ q : Fin (n+2), q ≠ p → Tight (card G q))
    (companions : ∀ i j : Fin (n+1), i < j → ¬ (i = a ∧ j = b) → Reach (card G p) i j)
    (fork : ∃ q, ∃ i j k : Fin (n+1),
      i ≠ j ∧ card G q i k = true ∧ card G q j k = true)
    (d : SameDeck G H) : Iso G H := by
  obtain ⟨π,hπ⟩ := d
  have hW (q : Fin (n+2)) : WellFounded (fun i j => card H q i j = true) := by
    obtain ⟨t,rfl⟩ := π.surjective q
    exact wf_of_iso (card_wf (wf_of_forward gF) t) (hπ t)
  obtain ⟨q,i,j,k,hij,ik,jk⟩ := fork
  obtain ⟨ρ,hρ⟩ := hπ q
  have forkH : ∃ x y z, x ≠ y ∧ H x z = true ∧ H y z = true :=
    ⟨(π q).succAbove (ρ i), (π q).succAbove (ρ j), (π q).succAbove (ρ k),
      fun he => hij (ρ.injective (Fin.succAbove_right_injective he)),
      (hρ i k).symm.trans ik, (hρ j k).symm.trans jk⟩
  obtain ⟨σ,hF⟩ := topological_numbering H
    (wf_of_cards_and_fork (by omega) hW forkH)
  have eq := reconstruct_one_bad_ordered hn gF hF gT p a b ab gap gGood companions
    (deck_rename_right σ ⟨π,hπ⟩)
  exact ⟨σ, fun u v => congrFun (congrFun eq u) v⟩

#print axioms reconstruct_one_bad

def Walk (G : Graph n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun i j => G i j = true)

theorem walk_chain {G : Graph n} {x y : Fin n} (xy : x ≤ y)
    (edges : ∀ u v : Fin n, x ≤ u → v ≤ y → v.val = u.val+1 → G u v = true) :
    Walk G x y := by
  have aux (d : ℕ) (y : Fin n) (xy : x ≤ y) (hd : y.val-x.val = d)
      (edges : ∀ u v : Fin n, x ≤ u → v ≤ y → v.val = u.val+1 → G u v = true) :
      Walk G x y := by
    induction d using Nat.strong_induction_on generalizing y with
    | h d ih =>
      have xy' : x.val ≤ y.val := xy
      by_cases h : x = y
      · subst y
        exact Relation.ReflTransGen.refl
      have hv : x.val < y.val := (lt_of_le_of_ne xy h : x < y)
      let j : Fin n := ⟨y.val-1, by have := y.isLt; omega⟩
      have xj : x ≤ j := by change x.val ≤ y.val-1; omega
      have jy : j ≤ y := by change y.val-1 ≤ y.val; omega
      have d' : j.val-x.val < d := by change y.val-1-x.val < d; omega
      have w := ih (j.val-x.val) d' j xj rfl (fun u v h₁ h₂ h₃ => edges u v h₁ (h₂.trans jy) h₃)
      exact Relation.ReflTransGen.tail w (edges j y xj le_rfl (by change y.val = y.val-1+1; omega))
  exact aux _ y xy rfl edges

theorem shortcut_cards {G : Graph (n+1)} (gt : Tight G) (p : Fin (n+1))
    (skip : ∀ i j : Fin (n+1), j.val = i.val+2 →
      G i j = decide (p.val ≠ i.val+1))
    (q : Fin (n+1)) (a b : Fin n) (ab : b.val = a.val+1) :
    card G q a b = decide (p ≠ q ∨ q.val ≠ a.val+1) := by
  have eqv : p.val = q.val ↔ p = q := Fin.ext_iff.symm
  by_cases x : a.castSucc < q <;> by_cases y : b.castSucc < q
  · have h : q.val ≠ a.val+1 := by change b.val < q.val at y; omega
    rw [card, Fin.succAbove_of_castSucc_lt _ _ x, Fin.succAbove_of_castSucc_lt _ _ y]
    rw [gt _ _ ab]
    exact (decide_eq_true (Or.inr h)).symm
  · have h₁ : a.val < q.val := x
    have h₂ : q.val ≤ b.val := le_of_not_gt y
    have h : q.val = a.val+1 := by omega
    rw [card, Fin.succAbove_of_castSucc_lt _ _ x, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt y)]
    rw [skip _ _ (by simp only [Fin.val_castSucc,Fin.val_succ]; omega)]
    by_cases e : p = q
    · subst p
      simp [h]
    · have ep : p.val ≠ a.val+1 := by rw [← h]; exact fun he => e (eqv.mp he)
      simp [ep,e]
  · change ¬ a.val < q.val at x
    change b.val < q.val at y
    omega
  · have h₁ : q.val ≤ a.val := le_of_not_gt x
    have h : q.val ≠ a.val+1 := by omega
    rw [card, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt x),
      Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt y)]
    rw [gt _ _ (by simp only [Fin.val_succ]; omega)]
    exact (decide_eq_true (Or.inr h)).symm

/-- One missing two-step shortcut is allowed when all three-step shortcuts are
present. Longer arcs are unrestricted, and the comparison digraph is arbitrary. -/
theorem reconstruct_one_missing_shortcut {G H : Graph (n+2)} (hn : 2 ≤ n)
    (gF : Forward G) (gT : Tight G)
    (p : Fin (n+2)) (hp₀ : 0 < p.val) (hp₁ : p.val < n+1)
    (skip : ∀ i j : Fin (n+2), j.val = i.val+2 →
      G i j = decide (p.val ≠ i.val+1))
    (cross : ∀ i j : Fin (n+2), j.val = i.val+3 → G i j = true)
    (d : SameDeck G H) : Iso G H := by
  let a : Fin (n+1) := ⟨p.val-1, by omega⟩
  let b : Fin (n+1) := ⟨p.val, hp₁⟩
  have aV : a.val = p.val-1 := rfl
  have bV : b.val = p.val := rfl
  have ab : b.val = a.val+1 := by omega
  have gap : card G p a b = false := by
    rw [shortcut_cards gT p skip p a b ab]
    simp [bV,← ab]
  have good (q : Fin (n+2)) (h : q ≠ p) : Tight (card G q) := by
    intro i j ij
    rw [shortcut_cards gT p skip q i j ij]
    exact decide_eq_true (Or.inl (Ne.symm h))
  have straight (i j : Fin (n+1)) (ij : j.val = i.val+1)
      (neq : p.val ≠ i.val+1) : card G p i j = true := by
    rw [shortcut_cards gT p skip p i j ij]
    exact decide_eq_true (Or.inr neq)
  have across (i j : Fin (n+1)) (ij : j.val = i.val+2)
      (hi : i.val < p.val) (hj : p.val ≤ j.val) : card G p i j = true := by
    rw [card,Fin.succAbove_of_castSucc_lt _ _ hi, Fin.succAbove_of_le_castSucc _ _ hj]
    exact cross _ _ (by simp only [Fin.val_succ,Fin.val_castSucc]; omega)
  have path (x y : Fin (n+1)) (xy : x ≤ y)
      (side : y.val < p.val ∨ p.val ≤ x.val) : Walk (card G p) x y := by
    apply walk_chain xy
    intro u v xu vy adj
    have xu' : x.val ≤ u.val := xu
    have vy' : v.val ≤ y.val := vy
    apply straight u v adj
    rcases side with h | h <;> omega
  have companions (i j : Fin (n+1)) (ij : i < j) (exception : ¬(i=a ∧ j=b)) :
      Reach (card G p) i j := by
    have ij' : i.val < j.val := ij
    apply (Relation.reflTransGen_iff_eq_or_transGen.mp
      (show Walk (card G p) i j from ?_)).resolve_left (ne_of_gt ij)
    by_cases leftSide : j.val < p.val
    · exact path i j ij.le (Or.inl leftSide)
    by_cases rightSide : p.val ≤ i.val
    · exact path i j ij.le (Or.inr rightSide)
    by_cases ha : i = a
    · have jn : j ≠ b := fun e => exception ⟨ha,e⟩
      have jn' : j.val ≠ b.val := fun he => jn (Fin.ext he)
      let w : Fin (n+1) := ⟨p.val+1, by omega⟩
      have wV : w.val = p.val+1 := rfl
      have iV : i.val = a.val := congrArg Fin.val ha
      have e := across i w (by omega) (by omega) (by omega)
      have wj : w ≤ j := by change w.val ≤ j.val; omega
      have iw : Walk (card G p) i w := Relation.ReflTransGen.single e
      exact iw.trans (path w j wj (Or.inr (by omega)))
    · have ha' : i.val ≠ a.val := fun he => ha (Fin.ext he)
      let z : Fin (n+1) := ⟨p.val-2, by omega⟩
      have zV : z.val = p.val-2 := rfl
      have iz : i ≤ z := by change i.val ≤ z.val; omega
      have e := across z b (by omega) (by omega) (by omega)
      have bj : b ≤ j := by change b.val ≤ j.val; omega
      exact ((path i z iz (Or.inl (by omega))).tail e).trans (path b j bj (Or.inr (by omega)))
  have fork : ∃ q, ∃ i j k : Fin (n+1), i ≠ j ∧ card G q i k = true ∧ card G q j k = true := by
    let i : Fin (n+1) := ⟨0, by omega⟩
    let j : Fin (n+1) := ⟨1, by omega⟩
    let k : Fin (n+1) := ⟨2, by omega⟩
    have ne : i ≠ j := by
      intro e
      have h : 0 = 1 := congrArg Fin.val e
      omega
    by_cases c : p.val = 1
    · refine ⟨0,i,j,k,ne,?_,?_⟩
      · rw [card,Fin.succAbove_zero,skip _ _ (by change 3 = 1+2; decide)]
        exact decide_eq_true (by change p.val ≠ 2; omega)
      · rw [card,Fin.succAbove_zero]
        exact gT _ _ (by change 3 = 2+1; decide)
    · refine ⟨Fin.last _,i,j,k,ne,?_,?_⟩
      · rw [card,Fin.succAbove_last,skip _ _ (by change 2 = 0+2; decide)]
        exact decide_eq_true c
      · rw [card,Fin.succAbove_last]
        exact gT _ _ (by change 2 = 1+1; decide)
  exact reconstruct_one_bad hn gF gT p a b ab gap good companions fork d

#print axioms reconstruct_one_missing_shortcut
end DagPathExtra
