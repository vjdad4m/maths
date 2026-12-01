import DagPathMany

namespace DagPathDense
open DagPathSquare DagPathExtra DagPathMany

theorem reconstruct_with_tight_comparison {G H : Graph (n+2)}
    (gF : Forward G) (hF : Forward H) (gT : Tight G)
    (bad : Fin (n+2) → Prop) [DecidablePred bad]
    (internal : ∀ p : Fin (n+2), bad p → 0 < p.val ∧ p.val < n+1)
    (hT : Tight H)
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
  have transfer (p : Fin (n+2)) (hp : bad p) :
      π p = p ∧ ∃ a b : Fin (n+1), b.val = a.val+1 ∧
        p.val = a.val+1 ∧ card G p a b = false ∧ card H p a b = false ∧
        ∃ σ : Equiv.Perm (Fin (n+1)),
          (∀ i j, card G p i j = card H p (σ i) (σ j)) ∧
            ((σ : Fin (n+1) → Fin (n+1)) = id ∨
              (σ : Fin (n+1) → Fin (n+1)) = Equiv.swap a b) := by
    obtain ⟨a,b,ab,gap,comp⟩ := exceptional_card gT bad p hp
      (internal _ hp).1 (internal _ hp).2 skip cross
    have hgap : card H (π p) a b = false :=
      bad_card_gap (forward_card gF p) (forward_card hF (π p)) ab gap comp (hπ p)
    have pv := bad_index_if_tight gT p ab gap
    have qv := bad_index_if_tight hT (π p) ab hgap
    have pe : π p = p := Fin.ext (qv.trans pv.symm)
    obtain ⟨σ,e⟩ := hπ p
    rw [pe] at hgap e
    exact ⟨pe,a,b,ab,pv,gap,hgap,σ,e,gap_iso_orders (forward_card hF p) ab comp σ e⟩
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
  have unavailable (p : Fin (n+2)) (l : i < p) (r : p < j) : bad p := by
    by_contra he
    exact none ⟨p,(usable _).2 he,l,r⟩
  by_cases far : i.val+4 ≤ j.val
  · let p : Fin (n+2) := ⟨i.val+2, by have := j.isLt; omega⟩
    have pV : p.val = i.val+2 := rfl
    have bp := unavailable p (by change i.val < p.val; omega) (by change p.val < j.val; omega)
    obtain ⟨_,a,b,ab,pv,_,_,σ,e,ord⟩ := transfer p bp
    let x : Fin (n+1) := ⟨i.val, by have := j.isLt; omega⟩
    let y : Fin (n+1) := ⟨j.val-1, by have := j.isLt; omega⟩
    have xV : x.val = i.val := rfl
    have yV : y.val = j.val-1 := rfl
    have ea : p.succAbove x = i := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by change x.val < p.val; omega)]
      exact Fin.ext (by change x.val = i.val; omega)
    have eb : p.succAbove y = j := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ y.val; omega)]
      exact Fin.ext (by change y.val+1 = j.val; omega)
    have xa : x ≠ a := fun h => by have e := congrArg Fin.val h; omega
    have xb : x ≠ b := fun h => by have e := congrArg Fin.val h; omega
    have ya : y ≠ a := fun h => by have e := congrArg Fin.val h; omega
    have yb : y ≠ b := fun h => by have e := congrArg Fin.val h; omega
    simpa only [card,ea,eb] using eq_card_outside_swap σ e ord x y xa xb ya yb
  let p : Fin (n+2) := ⟨i.val+1, by have := j.isLt; omega⟩
  have pV : p.val = i.val+1 := rfl
  have bp := unavailable p (by change i.val < p.val; omega) (by change p.val < j.val; omega)
  obtain ⟨_,a,b,ab,pv,gg,hg,σ,e,ord⟩ := transfer p bp
  have ea : p.succAbove a = i := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change a.val < p.val; omega)]
    exact Fin.ext (by change a.val = i.val; omega)
  by_cases two : j.val = i.val+2
  · have eb : p.succAbove b = j := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ b.val; omega)]
      exact Fin.ext (by change b.val+1 = j.val; omega)
    simpa only [card,ea,eb] using gg.trans hg.symm
  have three : j.val = i.val+3 := by omega
  let y : Fin (n+1) := ⟨j.val-1, by have := j.isLt; omega⟩
  have yV : y.val = j.val-1 := rfl
  have ey : p.succAbove y = j := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ y.val; omega)]
    exact Fin.ext (by change y.val+1 = j.val; omega)
  have ya : y ≠ a := fun h => by have e := congrArg Fin.val h; omega
  have yb : y ≠ b := fun h => by have e := congrArg Fin.val h; omega
  have gij : G i j = true := cross i j three (Or.inl bp)
  have gay : card G p a y = true := by simpa only [card,ea,ey] using gij
  have gby : card G p b y = true := by
    rw [card, ey, Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ b.val; omega)]
    exact gT _ _ (by change j.val = b.val+1+1; omega)
  have hij : H i j = true := by
    simpa only [card,ea,ey] using eq_card_from_swap_pair σ e ord y ya yb gay gby
  exact gij.trans hij.symm

#print axioms reconstruct_with_tight_comparison

theorem reach_adjacent {G : Graph n} (gF : Forward G)
    {i j : Fin n} (adj : j.val = i.val+1) (r : Reach G i j) :
    G i j = true := by
  cases r with
  | single e => exact e
  | @tail k j p e =>
    have hk : i.val < k.val :=
      reach_mono G (fun a b => a < b) (fun x y => lt_trans x y) gF p
    have hl : k.val < j.val := gF _ _ e
    omega

theorem reach_iso {G H : Graph n} (σ : Equiv.Perm (Fin n))
    (e : ∀ u v, G u v = H (σ u) (σ v)) {i j : Fin n} (p : Reach G i j) :
    Reach H (σ i) (σ j) := by
  induction p with
  | single ep => exact Relation.TransGen.single ((e _ _).symm.trans ep)
  | tail _ ep ih => exact Relation.TransGen.tail ih ((e _ _).symm.trans ep)

theorem unique_adjacent_gap_of_iso {G H : Graph n} {a b : Fin n}
    (hF : Forward H) (ab : b.val = a.val+1)
    (comp : ∀ i j : Fin n, i < j → ¬(i=a ∧ j=b) → Reach G i j)
    (iso : Iso G H) {i j : Fin n} (ij : j.val = i.val+1) (gap : H i j = false) :
    i = a ∧ j = b := by
  by_contra hex
  have ij' : i < j := by change i.val < j.val; omega
  obtain ⟨σ,e⟩ := iso
  have rs : Reach H i j := by
    rcases gap_iso_orders hF ab comp σ e with h | h
    · simpa only [h,id_eq] using reach_iso σ e (comp i j ij' hex)
    · let ρ := Equiv.swap a b
      obtain ⟨lt,neq⟩ := swap_preserves_nonexceptional ab ij' hex
      have r := reach_iso σ e (comp (ρ i) (ρ j) lt neq)
      simpa [h,ρ,Equiv.swap_apply_self] using r
  have e := reach_adjacent hF ij rs
  simp [gap] at e

theorem inherited_adjacent_gap {G : Graph (n+1)}
    {a b q : Fin (n+1)} (ab : b.val = a.val+1) (ha : a ≠ q) (hb : b ≠ q)
    (e : G a b = false) :
    ∃ u v : Fin n, v.val = u.val+1 ∧ card G q u v = false ∧
      (a.val = u.val ∨ a.val = u.val+1) := by
  obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq hb
  have uv : u < v := (Fin.strictMono_succAbove q).lt_iff_lt.mp (by
    rw [hu,hv]; change a.val < b.val; omega)
  have uv' : u.val < v.val := uv
  have gap : card G q u v = false := by simpa only [card,hu,hv] using e
  have hu' := congrArg Fin.val hu
  have hv' := congrArg Fin.val hv
  by_cases x : u.castSucc < q <;> by_cases y : v.castSucc < q
  · rw [Fin.succAbove_of_castSucc_lt _ _ x] at hu'
    rw [Fin.succAbove_of_castSucc_lt _ _ y] at hv'
    simp only [Fin.val_castSucc] at hu' hv'
    exact ⟨u,v,by omega,gap,Or.inl hu'.symm⟩
  · rw [Fin.succAbove_of_castSucc_lt _ _ x] at hu'
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt y)] at hv'
    simp only [Fin.val_castSucc,Fin.val_succ] at hu' hv'
    omega
  · change ¬ u.val < q.val at x
    change v.val < q.val at y
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt x)] at hu'
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt y)] at hv'
    simp only [Fin.val_succ] at hu' hv'
    exact ⟨u,v,by omega,gap,Or.inr hu'.symm⟩

theorem tight_comparison {G H : Graph (n+2)} (hn : 3 ≤ n)
    (hF : Forward H) (gT : Tight G)
    (bad : Fin (n+2) → Prop) [DecidablePred bad]
    (internal : ∀ p : Fin (n+2), bad p → 0 < p.val ∧ p.val < n+1)
    (skip : ∀ i j : Fin (n+2), (h : j.val = i.val+2) →
      G i j = decide (¬ bad ⟨i.val+1, by have := j.isLt; omega⟩))
    (cross : ∀ i j : Fin (n+2), (h : j.val = i.val+3) →
      (bad ⟨i.val+1, by have := j.isLt; omega⟩ ∨ bad ⟨i.val+2, by have := j.isLt; omega⟩) →
      G i j = true)
    (d : SameDeck G H) : Tight H := by
  classical
  obtain ⟨π,hπ⟩ := d
  have good (p : Fin (n+2)) (hp : ¬ bad p) : Tight (card H (π p)) := by
    have gGood : Tight (card G p) := by
      intro a b ab
      rw [shortcut_cards_general gT bad skip p a b ab]
      exact decide_eq_true (Or.inl hp)
    rw [← iso_eq_of_tight gGood (forward_card hF (π p)) (hπ p)]
    exact gGood
  let last : Fin (n+2) := Fin.last (n+1)
  have ez : ¬ bad 0 := fun h => by have e := (internal _ h).1; change 0 < 0 at e; omega
  have el : ¬ bad last := fun h => by have e := (internal _ h).2; change n+1 < n+1 at e; omega
  by_cases existsGood : ∃ r : Fin (n+2), r ≠ 0 ∧ r ≠ last ∧ ¬ bad r
  · obtain ⟨r,hz,hl,hr⟩ := existsGood
    exact tight_of_three_good (π.injective.ne (Ne.symm hz))
      (π.injective.ne (by intro e; have h : 0 = n+1 := congrArg Fin.val e; omega))
      (π.injective.ne hl) (good 0 ez) (good r hr) (good last el)
  intro a b ab
  by_contra fail
  have gap : H a b = false := Bool.eq_false_iff.mpr fail
  have atEnd (v : Fin (n+2)) (h : Tight (card H v)) : v = a ∨ v = b := by
    by_contra h'
    have ea : a ≠ v := fun he => h' (Or.inl he.symm)
    have eb : b ≠ v := fun he => h' (Or.inr he.symm)
    exact nonadjacent_deletion_preserves_gap ab ea eb gap h
  have e0 := atEnd (π 0) (good 0 ez)
  have eL := atEnd (π last) (good last el)
  have different : π 0 ≠ π last := π.injective.ne (by
    intro e
    have he : 0 = n+1 := congrArg Fin.val e
    omega)
  have notEnds (r : Fin (n+2)) (rz : r ≠ 0) (rl : r ≠ last) :
      a ≠ π r ∧ b ≠ π r := by
    have z : π r ≠ π 0 := π.injective.ne rz
    have l : π r ≠ π last := π.injective.ne rl
    rcases e0 with h | h <;> rcases eL with k | k
    · exact False.elim (different (h.trans k.symm))
    · exact ⟨fun e => z (e.symm.trans h.symm), fun e => l (e.symm.trans k.symm)⟩
    · exact ⟨fun e => l (e.symm.trans k.symm), fun e => z (e.symm.trans h.symm)⟩
    · exact False.elim (different (h.trans k.symm))
  have rank (r : Fin (n+2)) (rz : r ≠ 0) (rl : r ≠ last) :
      a.val = r.val-1 ∨ a.val = r.val := by
    have br : bad r := by
      by_contra h
      exact existsGood ⟨r,rz,rl,h⟩
    obtain ⟨u,v,uv,g,comp⟩ := exceptional_card gT bad r br
      (internal _ br).1 (internal _ br).2 skip cross
    have rv := bad_index_if_tight gT _ uv g
    obtain ⟨i,j,ij,h,tr⟩ := inherited_adjacent_gap ab (notEnds r rz rl).1 (notEnds r rz rl).2 gap
    have ie := (unique_adjacent_gap_of_iso (forward_card hF (π r)) uv comp (hπ r) ij h).1
    have ev := congrArg Fin.val ie
    rcases tr with t | t
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let x : Fin (n+2) := ⟨1, by omega⟩
  let y : Fin (n+2) := ⟨3, by omega⟩
  have a0 := rank x (fun e => by have h : 1 = 0 := congrArg Fin.val e; omega)
    (fun e => by have h : 1 = n+1 := congrArg Fin.val e; omega)
  have a2 := rank y (fun e => by have h : 3 = 0 := congrArg Fin.val e; omega)
    (fun e => by have h : 3 = n+1 := congrArg Fin.val e; omega)
  change a.val = 0 ∨ a.val = 1 at a0
  change a.val = 2 ∨ a.val = 3 at a2
  omega

#print axioms tight_comparison

/-- A DAG with a spanning directed path is recoverable if each missing two-step
shortcut is bridged by the neighboring three-step arcs. There is no restriction
on how many shortcuts are missing or how they are arranged. The competing
digraph is arbitrary. At least five vertices are needed. -/
theorem reconstruct_bridge {G H : Graph (n+2)} (hn : 3 ≤ n)
    (gF : Forward G) (gT : Tight G)
    (bad : Fin (n+2) → Prop) [DecidablePred bad]
    (internal : ∀ p : Fin (n+2), bad p → 0 < p.val ∧ p.val < n+1)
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
  let q : Fin (n+2) := Fin.last (n+1)
  let a : Fin (n+1) := ⟨0, by omega⟩
  let b : Fin (n+1) := ⟨1, by omega⟩
  let c : Fin (n+1) := ⟨2, by omega⟩
  let e : Fin (n+1) := ⟨3, by omega⟩
  have cardFork : ∃ i j k : Fin (n+1),
      i ≠ j ∧ card G q i k = true ∧ card G q j k = true := by
    by_cases h : bad (⟨1, by omega⟩ : Fin (n+2))
    · refine ⟨a,c,e,(fun h => by have v : 0 = 2 := congrArg Fin.val h; omega),?_,?_⟩
      · rw [card,Fin.succAbove_last]
        exact cross _ _ (by change 3 = 0+3; decide) (Or.inl h)
      · rw [card,Fin.succAbove_last]
        exact gT _ _ (by change 3 = 2+1; decide)
    · refine ⟨a,b,c,(fun h => by have v : 0 = 1 := congrArg Fin.val h; omega),?_,?_⟩
      · rw [card,Fin.succAbove_last,skip _ _ (by change 2 = 0+2; decide)]
        exact decide_eq_true h
      · rw [card,Fin.succAbove_last]
        exact gT _ _ (by change 2 = 1+1; decide)
  obtain ⟨x,y,z,ne,gx,gy⟩ := cardFork
  obtain ⟨ρ,hρ⟩ := hπ q
  have forkH : ∃ u v w, u ≠ v ∧ H u w = true ∧ H v w = true :=
    ⟨(π q).succAbove (ρ x), (π q).succAbove (ρ y), (π q).succAbove (ρ z),
      fun he => ne (ρ.injective (Fin.succAbove_right_injective he)),
      (hρ x z).symm.trans gx, (hρ y z).symm.trans gy⟩
  obtain ⟨σ,hF⟩ := topological_numbering H
    (wf_of_cards_and_fork (by omega) hW forkH)
  have d' := deck_rename_right σ ⟨π,hπ⟩
  have t := tight_comparison hn hF gT bad internal skip cross d'
  have eq := reconstruct_with_tight_comparison gF hF gT bad internal t skip cross d'
  exact ⟨σ, fun u v => congrFun (congrFun eq u) v⟩

/-- Same theorem with an existential forward ordering, so the given vertex
labels need not already form the spanning path. -/
theorem reconstruct_unlabeled_bridge {G H : Graph (n+2)} (hn : 3 ≤ n)
    (w : ∃ σ : Equiv.Perm (Fin (n+2)),
      Forward (rename G σ) ∧ Tight (rename G σ) ∧
      ∃ bad : Fin (n+2) → Bool,
        (∀ p : Fin (n+2), bad p = true → 0 < p.val ∧ p.val < n+1) ∧
        (∀ i j : Fin (n+2), (h : j.val=i.val+2) →
          (rename G σ) i j = !bad ⟨i.val+1, by have := j.isLt; omega⟩) ∧
        (∀ i j : Fin (n+2), (h : j.val=i.val+3) →
          (bad ⟨i.val+1, by have := j.isLt; omega⟩ = true ∨
           bad ⟨i.val+2, by have := j.isLt; omega⟩ = true) →
          (rename G σ) i j = true))
    (d : SameDeck G H) : Iso G H := by
  obtain ⟨σ,gF,gT,bad,internal,skip,cross⟩ := w
  have dm := deck_symm_dag (deck_rename_right σ (deck_symm_dag d))
  obtain ⟨τ,hτ⟩ := reconstruct_bridge hn gF gT (fun p => bad p = true) internal
    (fun i j e => by simpa using (skip i j e)) cross dm
  exact ⟨σ.symm.trans τ, fun i j => by
    simpa only [rename, Equiv.apply_symm_apply, Equiv.trans_apply] using
      hτ (σ.symm i) (σ.symm j)⟩

def chainPlus : Graph 4 := fun i j =>
  (i.val+1 == j.val) || (i == 0 && j == 3)

def diamond : Graph 4 := fun i j =>
  (i == 0 && (j == 1 || j == 2)) || ((i == 1 || i == 2) && j == 3)

theorem bridge_sharp_at_four :
    Forward chainPlus ∧ Tight chainPlus ∧
    (∀ i j : Fin 4, j.val = i.val+3 → chainPlus i j = true) ∧
    SameDeck chainPlus diamond ∧ ¬ Iso chainPlus diamond := by
  refine ⟨by unfold Forward; decide,by unfold Tight; decide,by decide,?_,?_⟩
  · let π : Equiv.Perm (Fin 4) :=
      (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap (2 : Fin 4) 3)
    refine ⟨π, fun p => ⟨Equiv.refl _, ?_⟩⟩
    revert p
    decide
  · rintro ⟨σ,iso⟩
    have e (i j k l : Fin 4) :
        ¬ (diamond i j = true ∧ diamond j k = true ∧ diamond k l = true) := by
      revert i j k l
      decide
    have a : diamond (σ 0) (σ 1) = true := (iso 0 1).symm.trans (by decide)
    have b : diamond (σ 1) (σ 2) = true := (iso 1 2).symm.trans (by decide)
    have c : diamond (σ 2) (σ 3) = true := (iso 2 3).symm.trans (by decide)
    exact e _ _ _ _ ⟨a,b,c⟩

#print axioms reconstruct_bridge
#print axioms reconstruct_unlabeled_bridge
#print axioms bridge_sharp_at_four

/-- In a forward ordering, at most one ordered pair fails to be connected by a
directed path (equivalently, at most one unordered pair is incomparable). -/
def OneIncomparability (G : Graph n) :=
  ∀ i j k l : Fin n, i < j → k < l → ¬ Reach G i j → ¬ Reach G k l → i = k ∧ j = l

theorem reach_two_step {G : Graph n} (gF : Forward G)
    {x y z : Fin n} (xy : y.val = x.val+1) (yz : z.val = y.val+1)
    (h : G x y = false ∨ G y z = false) (r : Reach G x z) : G x z = true := by
  cases r with
  | single e => exact e
  | @tail k z p e =>
    have hk : x.val < k.val :=
      reach_mono G (fun a b => a < b) (fun u v => lt_trans u v) gF p
    have hl : k.val < z.val := gF _ _ e
    have eq : k = y := Fin.ext (by omega)
    subst k
    have e' := reach_adjacent gF xy p
    rcases h with h | h
    · simp [h] at e'
    · simp [h] at e

/-- A deck-intrinsic form of the bridged-spine theorem: for a DAG with a
spanning directed path, every one-vertex deletion leaves at most one incomparable
pair in its reachability order. Under this condition the deck determines it. -/
theorem reconstruct_near_total_cards {G H : Graph (n+2)} (hn : 3 ≤ n)
    (gF : Forward G) (gT : Tight G)
    (nearly : ∀ p : Fin (n+2), OneIncomparability (card G p))
    (d : SameDeck G H) : Iso G H := by
  classical
  let bad : Fin (n+2) → Prop := fun p =>
    ∃ i j : Fin (n+2), p.val = i.val+1 ∧ j.val = i.val+2 ∧ G i j = false
  have internal (p : Fin (n+2)) (hp : bad p) : 0 < p.val ∧ p.val < n+1 := by
    obtain ⟨i,j,pi,ji,_⟩ := hp
    have := j.isLt
    omega
  have skip (i j : Fin (n+2)) (h : j.val=i.val+2) :
      G i j = decide (¬ bad ⟨i.val+1, by have := j.isLt; omega⟩) := by
    by_cases g : G i j = true
    · rw [g]
      symm
      apply decide_eq_true
      intro b
      obtain ⟨u,v,h₁,h₂,he⟩ := b
      have h₁' : i.val+1 = u.val+1 := h₁
      have ea : u=i := Fin.ext (by omega)
      have eb : v=j := Fin.ext (by omega)
      rw [ea,eb,g] at he
      contradiction
    · have g' : G i j = false := Bool.eq_false_iff.mpr g
      rw [g']
      have bp : bad ⟨i.val+1, by have := j.isLt; omega⟩ := ⟨i,j,rfl,h,g'⟩
      simp [bp]
  apply reconstruct_bridge hn gF gT bad internal skip _ d
  intro i j h bp
  have jL := j.isLt
  let x : Fin (n+1) := ⟨i.val, by omega⟩
  let y : Fin (n+1) := ⟨i.val+1, by omega⟩
  let z : Fin (n+1) := ⟨i.val+2, by omega⟩
  have xy : y.val=x.val+1 := rfl
  have yz : z.val=y.val+1 := rfl
  have xl : x < y := by change i.val < i.val+1; omega
  have yl : y < z := by change i.val+1 < i.val+2; omega
  have xz : x < z := xl.trans yl
  obtain ⟨p,hp,mid,hole⟩ : ∃ p : Fin (n+2), bad p ∧
      (p.val = i.val+1 ∨ p.val=i.val+2) ∧
      (card G p x y = false ∨ card G p y z = false) := by
    rcases bp with f | f
    · let p : Fin (n+2) := ⟨i.val+1, by omega⟩
      refine ⟨p,f,Or.inl rfl,Or.inl ?_⟩
      rw [shortcut_cards_general gT bad skip p x y xy]
      have eq : p.val = x.val+1 := rfl
      have f' : bad p := f
      simp [f',eq]
    · let p : Fin (n+2) := ⟨i.val+2, by omega⟩
      refine ⟨p,f,Or.inr rfl,Or.inr ?_⟩
      rw [shortcut_cards_general gT bad skip p y z yz]
      have eq : p.val = y.val+1 := rfl
      have f' : bad p := f
      simp [f',eq]
  have gf := forward_card gF p
  have path : Reach (card G p) x z := by
    by_contra ho
    rcases hole with h₁ | h₂
    · have hxy : ¬ Reach (card G p) x y := fun r => by
        have e := reach_adjacent gf xy r
        simp [h₁] at e
      exact (ne_of_gt yl) (nearly p x z x y xz xl ho hxy).2
    · have hyz : ¬ Reach (card G p) y z := fun r => by
        have e := reach_adjacent gf yz r
        simp [h₂] at e
      exact (ne_of_lt xl) (nearly p x z y z xz yl ho hyz).1
  have e := reach_two_step gf xy yz hole path
  have ex : p.succAbove x = i := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < p.val; omega)]
    rfl
  have ez : p.succAbove z = j := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by change p.val ≤ i.val+2; omega)]
    exact Fin.ext (by change i.val+2+1 = j.val; omega)
  simpa only [card,ex,ez] using e

#print axioms reconstruct_near_total_cards
end DagPathDense
