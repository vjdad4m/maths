import DagPathExtra

namespace DagPathMany
open DagPathSquare DagPathExtra

/-- Each deletion is individually determined by whether its corresponding shortcut
is missing; other missing shortcuts cannot create a second adjacent hole in this card. -/
theorem shortcut_cards_general {G : Graph (n+1)} (gt : Tight G) (bad : Fin (n+1) → Prop) [DecidablePred bad]
    (skip : ∀ i j : Fin (n+1), (h : j.val = i.val+2) →
      G i j = decide (¬ bad ⟨i.val+1, by have := j.isLt; omega⟩))
    (q : Fin (n+1)) (a b : Fin n) (ab : b.val = a.val+1) :
    card G q a b = decide (¬ bad q ∨ q.val ≠ a.val+1) := by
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
    have eq : (⟨a.val+1, by have := q.isLt; omega⟩ : Fin (n+1)) = q :=
      Fin.ext h.symm
    simp [eq,h]
  · change ¬ a.val < q.val at x
    change b.val < q.val at y
    omega
  · have h₁ : q.val ≤ a.val := le_of_not_gt x
    have h : q.val ≠ a.val+1 := by omega
    rw [card, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt x),
      Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt y)]
    rw [gt _ _ (by simp only [Fin.val_succ]; omega)]
    exact (decide_eq_true (Or.inr h)).symm

theorem exceptional_card {G : Graph (n+2)} (gT : Tight G)
    (bad : Fin (n+2) → Prop) [DecidablePred bad]
    (p : Fin (n+2)) (hb : bad p) (hp₀ : 0 < p.val) (hp₁ : p.val < n+1)
    (skip : ∀ i j : Fin (n+2), (h : j.val = i.val+2) →
      G i j = decide (¬ bad ⟨i.val+1, by have := j.isLt; omega⟩))
    (cross : ∀ i j : Fin (n+2), (h : j.val = i.val+3) →
      (bad ⟨i.val+1, by have := j.isLt; omega⟩ ∨ bad ⟨i.val+2, by have := j.isLt; omega⟩) →
      G i j = true) :
    ∃ a b : Fin (n+1), b.val = a.val+1 ∧ card G p a b = false ∧
      (∀ i j : Fin (n+1), i < j → ¬ (i=a ∧ j=b) → Reach (card G p) i j) := by
  let a : Fin (n+1) := ⟨p.val-1, by omega⟩
  let b : Fin (n+1) := ⟨p.val, hp₁⟩
  have aV : a.val = p.val-1 := rfl
  have bV : b.val = p.val := rfl
  have ab : b.val = a.val+1 := by omega
  have gap : card G p a b = false := by
    rw [shortcut_cards_general gT bad skip p a b ab]
    simp [hb,bV,← ab]
  have straight (i j : Fin (n+1)) (ij : j.val = i.val+1)
      (neq : p.val ≠ i.val+1) : card G p i j = true := by
    rw [shortcut_cards_general gT bad skip p i j ij]
    exact decide_eq_true (Or.inr neq)
  have across (i j : Fin (n+1)) (ij : j.val = i.val+2)
      (hi : i.val < p.val) (hj : p.val ≤ j.val) : card G p i j = true := by
    rw [card,Fin.succAbove_of_castSucc_lt _ _ hi, Fin.succAbove_of_le_castSucc _ _ hj]
    apply cross _ _ (by simp only [Fin.val_succ,Fin.val_castSucc]; omega)
    by_cases k : p.val = i.val+1
    · left
      have e : (⟨i.val+1, by omega⟩ : Fin (n+2)) = p := Fin.ext k.symm
      simpa only [Fin.val_castSucc,e] using hb
    · right
      have k' : p.val = i.val+2 := by omega
      have e : (⟨i.val+2, by omega⟩ : Fin (n+2)) = p := Fin.ext k'.symm
      simpa only [Fin.val_castSucc,e] using hb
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
  exact ⟨a,b,ab,gap,companions⟩


theorem tight_of_three_good {G : Graph (n+1)} {p q r : Fin (n+1)}
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (hp : Tight (card G p)) (hq : Tight (card G q)) (hr : Tight (card G r)) :
    Tight G := by
  intro a b ab
  by_contra e
  have f : G a b = false := Bool.eq_false_iff.mpr e
  have atEnd (v : Fin (n+1)) (h : Tight (card G v)) : v = a ∨ v = b := by
    by_contra h'
    have ea : a ≠ v := fun he => h' (Or.inl he.symm)
    have eb : b ≠ v := fun he => h' (Or.inr he.symm)
    exact nonadjacent_deletion_preserves_gap ab ea eb f h
  rcases atEnd p hp with rfl | rfl <;> rcases atEnd q hq with rfl | rfl <;>
    rcases atEnd r hr with rfl | rfl <;> contradiction

theorem good_one_or_two {n : ℕ} (hn : 2 ≤ n)
    (bad : Fin (n+2) → Prop)
    (sep : ∀ i j : Fin (n+2), j.val = i.val+1 → bad i → ¬ bad j) :
    ¬ bad (⟨1, by omega⟩ : Fin (n+2)) ∨ ¬ bad (⟨2, by omega⟩ : Fin (n+2)) := by
  classical
  by_cases e : bad (⟨1, by omega⟩ : Fin (n+2))
  · exact Or.inr (sep _ _ rfl e)
  · exact Or.inl e

theorem reconstruct_separated_ordered {G H : Graph (n+2)} (hn : 2 ≤ n)
    (gF : Forward G) (hF : Forward H) (gT : Tight G)
    (bad : Fin (n+2) → Prop) [DecidablePred bad]
    (internal : ∀ p : Fin (n+2), bad p → 0 < p.val ∧ p.val < n+1)
    (sep : ∀ i j : Fin (n+2), j.val = i.val+1 → bad i → ¬ bad j)
    (skip : ∀ i j : Fin (n+2), (h : j.val = i.val+2) →
      G i j = decide (¬ bad ⟨i.val+1, by have := j.isLt; omega⟩))
    (cross : ∀ i j : Fin (n+2), (h : j.val = i.val+3) →
      (bad ⟨i.val+1, by have := j.isLt; omega⟩ ∨ bad ⟨i.val+2, by have := j.isLt; omega⟩) →
      G i j = true)
    (d : SameDeck G H) : G = H := by
  classical
  obtain ⟨π,hπ⟩ := d
  have good (p : Fin (n+2)) (hp : ¬ bad p) : Tight (card G p) := by
    intro a b ab
    rw [shortcut_cards_general gT bad skip p a b ab]
    exact decide_eq_true (Or.inl hp)
  have sameGood (p : Fin (n+2)) (hp : ¬ bad p) : card G p = card H (π p) :=
    iso_eq_of_tight (good p hp) (forward_card hF (π p)) (hπ p)
  have goodH (p : Fin (n+2)) (hp : ¬ bad p) : Tight (card H (π p)) := by
    rw [← sameGood p hp]
    exact good p hp
  let last : Fin (n+2) := Fin.last (n+1)
  have ez : ¬ bad 0 := fun h => by have e := (internal _ h).1; change 0 < 0 at e; omega
  have el : ¬ bad last := fun h => by have e := (internal _ h).2; change n+1 < n+1 at e; omega
  obtain ⟨r,hr,rz,rl⟩ : ∃ r : Fin (n+2), ¬ bad r ∧ 0 < r.val ∧ r.val < n+1 := by
    rcases good_one_or_two hn bad sep with h | h
    · exact ⟨⟨1, by omega⟩, h, by change 0 < 1; decide, by change 1 < n+1; omega⟩
    · exact ⟨⟨2, by omega⟩, h, by change 0 < 2; decide, by change 2 < n+1; omega⟩
  have hT : Tight H := by
    apply tight_of_three_good
      (p := π 0) (q := π r) (r := π last)
    · intro eq
      have e := congrArg Fin.val (π.injective eq)
      change 0 = r.val at e
      omega
    · intro eq
      have e := congrArg Fin.val (π.injective eq)
      change 0 = n+1 at e
      omega
    · intro eq
      have e := congrArg Fin.val (π.injective eq)
      change r.val = n+1 at e
      omega
    · exact goodH 0 ez
    · exact goodH r hr
    · exact goodH last el
  have transfer (p : Fin (n+2)) (hp : bad p) :
      π p = p ∧ ∃ a b : Fin (n+1), b.val = a.val+1 ∧
        p.val = a.val+1 ∧ card G p a b = false ∧ card H p a b = false := by
    obtain ⟨a,b,ab,gap,comp⟩ := exceptional_card gT bad p hp
      (internal _ hp).1 (internal _ hp).2 skip cross
    have hgap : card H (π p) a b = false :=
      bad_card_gap (forward_card gF p) (forward_card hF (π p)) ab gap comp (hπ p)
    have pv := bad_index_if_tight gT p ab gap
    have qv := bad_index_if_tight hT (π p) ab hgap
    have pe : π p = p := Fin.ext (qv.trans pv.symm)
    exact ⟨pe,a,b,ab,pv,gap,by rwa [pe] at hgap⟩
  let useCards : Finset (Fin (n+2)) := Finset.univ.filter fun p => ¬bad p
  have usable (p : Fin (n+2)) : p ∈ useCards ↔ ¬ bad p := by simp [useCards]
  have same : useCards.map π.toEmbedding = useCards := by
    ext q
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      apply (usable _).2
      intro hu'
      have same := (transfer (π u) hu').1
      have pe : π u = u := π.injective same
      exact (usable _).1 hu (pe ▸ hu')
    · intro h
      obtain ⟨u,rfl⟩ := π.surjective q
      refine Finset.mem_map.mpr ⟨u,(usable _).2 ?_,rfl⟩
      intro hu
      exact (usable _).1 h ((transfer u hu).1.symm ▸ hu)
  apply reconstruct_from_selected_cards gF hF useCards π same
    (fun u hu => sameGood u ((usable _).1 hu))
  intro i j ij none
  have ij' : i.val < j.val := ij
  by_cases adj : j.val = i.val+1
  · rw [gT _ _ adj, hT _ _ adj]
  let p : Fin (n+2) := ⟨i.val+1, by have := j.isLt; omega⟩
  have pV : p.val = i.val+1 := rfl
  have bp : bad p := by
    by_contra he
    exact none ⟨p,(usable _).2 he,by change i.val < p.val; omega,
      by change p.val < j.val; omega⟩
  have jV : j.val = i.val+2 := by
    by_contra hj
    let q : Fin (n+2) := ⟨i.val+2, by have := j.isLt; omega⟩
    have qV : q.val = i.val+2 := rfl
    have bq : ¬ bad q := sep p q (by omega) bp
    exact none ⟨q,(usable _).2 bq,by change i.val < q.val; omega,
      by change q.val < j.val; omega⟩
  obtain ⟨_,a,b,ab,pv,gg,hg⟩ := transfer p bp
  have ea : p.succAbove a = i := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change a.val < p.val; omega)]
    exact Fin.ext (by change a.val = i.val; omega)
  have eb : p.succAbove b = j := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ b.val; omega)]
    exact Fin.ext (by change b.val+1 = j.val; omega)
  simpa only [card,ea,eb] using gg.trans hg.symm

/-- Arbitrarily many nonconsecutive two-step shortcuts may be missing, provided
the directed spanning path and local three-step arcs across any hole survive. This determines
the digraph among all digraphs, not just among DAGs. -/
theorem reconstruct_separated {G H : Graph (n+2)} (hn : 2 ≤ n)
    (gF : Forward G) (gT : Tight G)
    (bad : Fin (n+2) → Prop) [DecidablePred bad]
    (internal : ∀ p : Fin (n+2), bad p → 0 < p.val ∧ p.val < n+1)
    (sep : ∀ i j : Fin (n+2), j.val = i.val+1 → bad i → ¬ bad j)
    (skip : ∀ i j : Fin (n+2), (h : j.val = i.val+2) →
      G i j = decide (¬ bad ⟨i.val+1, by have := j.isLt; omega⟩))
    (cross : ∀ i j : Fin (n+2), (h : j.val = i.val+3) →
      (bad ⟨i.val+1, by have := j.isLt; omega⟩ ∨ bad ⟨i.val+2, by have := j.isLt; omega⟩) →
      G i j = true)
    (d : SameDeck G H) : Iso G H := by
  obtain ⟨π,hπ⟩ := d
  have hW (q : Fin (n+2)) : WellFounded (fun i j => card H q i j = true) := by
    obtain ⟨t,rfl⟩ := π.surjective q
    exact wf_of_iso (card_wf (wf_of_forward gF) t) (hπ t)
  let a : Fin (n+1) := ⟨0, by omega⟩
  let b : Fin (n+1) := ⟨1, by omega⟩
  let c : Fin (n+1) := ⟨2, by omega⟩
  have ne : a ≠ b := by
    intro e
    have h : 0 = 1 := congrArg Fin.val e
    omega
  obtain ⟨q,ga,gb⟩ : ∃ q : Fin (n+2), card G q a c = true ∧ card G q b c = true := by
    rcases good_one_or_two hn bad sep with h | h
    · refine ⟨Fin.last _,?_,?_⟩
      · rw [card,Fin.succAbove_last,skip _ _ (by change 2 = 0+2; decide)]
        exact decide_eq_true h
      · rw [card,Fin.succAbove_last]
        exact gT _ _ (by change 2 = 1+1; decide)
    · refine ⟨0,?_,?_⟩
      · rw [card,Fin.succAbove_zero,skip _ _ (by change 3 = 1+2; decide)]
        exact decide_eq_true h
      · rw [card,Fin.succAbove_zero]
        exact gT _ _ (by change 3 = 2+1; decide)
  obtain ⟨ρ,hρ⟩ := hπ q
  have forkH : ∃ x y z, x ≠ y ∧ H x z = true ∧ H y z = true :=
    ⟨(π q).succAbove (ρ a), (π q).succAbove (ρ b), (π q).succAbove (ρ c),
      fun he => ne (ρ.injective (Fin.succAbove_right_injective he)),
      (hρ a c).symm.trans ga, (hρ b c).symm.trans gb⟩
  obtain ⟨σ,hF⟩ := topological_numbering H
    (wf_of_cards_and_fork (by omega) hW forkH)
  have eq := reconstruct_separated_ordered hn gF hF gT bad internal sep skip cross
    (deck_rename_right σ ⟨π,hπ⟩)
  exact ⟨σ, fun i j => congrFun (congrFun eq i) j⟩

#print axioms reconstruct_separated

theorem gap_iso_orders {G H : Graph k} {a b : Fin k}
    (hF : Forward H) (ab : b.val = a.val+1)
    (comp : ∀ i j : Fin k, i < j → ¬ (i=a ∧ j=b) → Reach G i j)
    (σ : Equiv.Perm (Fin k)) (e : ∀ i j, G i j = H (σ i) (σ j)) :
    (σ : Fin k → Fin k) = id ∨ (σ : Fin k → Fin k) = Equiv.swap a b := by
  have compare {i j : Fin k} (p : Reach G i j) := iso_preserves_reach_order hF σ e p
  have ne : a ≠ b := by
    intro h
    have he := congrArg Fin.val h
    omega
  rcases lt_or_gt_of_ne (σ.injective.ne ne) with right | wrong
  · left
    apply StrictMono.eq_id
    intro i j ij
    by_cases ex : i=a ∧ j=b
    · rcases ex with ⟨rfl,rfl⟩
      exact right
    · exact compare (comp _ _ ij ex)
  · right
    let ρ := (Equiv.swap a b).trans σ
    have mono : StrictMono ρ := by
      intro i j ij
      by_cases ex : i=a ∧ j=b
      · rcases ex with ⟨rfl,rfl⟩
        simpa only [ρ,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] using wrong
      · obtain ⟨lt,nex⟩ := swap_preserves_nonexceptional ab ij ex
        exact compare (comp _ _ lt nex)
    have eq := mono.eq_id
    funext i
    have h := congrFun eq (Equiv.swap a b i)
    simpa [ρ,Equiv.swap_apply_self] using h

theorem eq_card_outside_swap {G H : Graph k} {a b : Fin k}
    (σ : Equiv.Perm (Fin k)) (e : ∀ i j, G i j = H (σ i) (σ j))
    (ord : (σ : Fin k → Fin k) = id ∨ (σ : Fin k → Fin k) = Equiv.swap a b)
    (x y : Fin k) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    G x y = H x y := by
  obtain h | h := ord
  · simpa only [h,id_eq] using e x y
  · simpa only [h,Equiv.swap_apply_of_ne_of_ne xa xb,Equiv.swap_apply_of_ne_of_ne ya yb]
      using e x y

theorem eq_card_from_swap_pair {G H : Graph k} {a b : Fin k}
    (σ : Equiv.Perm (Fin k)) (e : ∀ i j, G i j = H (σ i) (σ j))
    (ord : (σ : Fin k → Fin k) = id ∨ (σ : Fin k → Fin k) = Equiv.swap a b)
    (y : Fin k) (ya : y ≠ a) (yb : y ≠ b)
    (gay : G a y = true) (gby : G b y = true) : H a y = true := by
  obtain h | h := ord
  · simpa only [h,id_eq] using (e a y).symm.trans gay
  · simpa only [h,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ya yb]
      using (e b y).symm.trans gby

end DagPathMany
