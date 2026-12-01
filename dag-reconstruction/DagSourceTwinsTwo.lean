import DagSourceTwins

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagSourceTwins

namespace DagSourceTwinsTwo

def Critical (G : Graph n) (p : Fin n) :=
  ∃ v, v ∈ cardSources G p ∧ ¬ Source G v

noncomputable def criticals (G : Graph n) : Finset (Fin n) := by
  classical
  exact univ.filter (Critical G)

@[simp] theorem mem_criticals {G : Graph n} {p : Fin n} :
    p ∈ criticals G ↔ Critical G p := by classical simp [criticals]

theorem stable_of_not_critical {G : Graph n} {p : Fin n} (h : ¬ Critical G p) :
    cardSources G p = (sources G).erase p := by
  apply Subset.antisymm _ (orig_sources_survive p)
  intro i hi
  have hip := (mem_erase.mp (mem_filter.mp hi).1).1
  exact mem_erase.mpr ⟨hip, mem_sources.mpr (by
    by_contra hns
    exact h ⟨i,hi,hns⟩)⟩

theorem sole_predecessor {G : Graph n} {p v : Fin n} (hv : v ∈ cardSources G p)
    (hn : ¬ Source G v) :
    (univ : Finset (Fin n)).filter (fun x => x ≠ v ∧ G x v = true) = {p} := by
  have hvp := (mem_erase.mp (mem_filter.mp hv).1).1
  have ho := indeg_zero_iff.mp (mem_filter.mp hv).2
  have h : G p v = true := by
    by_cases hp : G p v = true
    · exact hp
    · exfalso
      apply hn
      apply indeg_zero_iff.mpr
      intro x _ hxv
      by_cases he : x = p
      · exact he ▸ Bool.eq_false_iff.mpr hp
      · exact ho x (mem_erase.mpr ⟨he,mem_univ _⟩) hxv
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hx
    by_contra he
    rw [ho x (mem_erase.mpr ⟨he,mem_univ _⟩) hx.1] at hx
    simp at hx
  · intro e
    subst x
    exact ⟨hvp.symm,h⟩

theorem critical_bound (G : Graph n) : (criticals G).card ≤ profile G univ 1 := by
  classical
  have h (p : Fin n) (hp : p ∈ criticals G) :
      ∃ v, (univ : Finset (Fin n)).filter (fun x => x ≠ v ∧ G x v = true) = {p} := by
    obtain ⟨v,hv,hn⟩ := mem_criticals.mp hp
    exact ⟨v,sole_predecessor hv hn⟩
  choose w hw using h
  unfold profile
  apply card_le_card_of_injOn (fun p => if hp : p ∈ criticals G then w p hp else p)
  · intro p hp
    simp only [Finset.mem_coe] at hp ⊢
    rw [dif_pos hp]
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold indeg
    rw [hw p hp, card_singleton]
  · intro p hp q hq he
    simp only [Finset.mem_coe] at hp hq
    simp only [dif_pos hp, dif_pos hq] at he
    have hp' := hw p hp
    rw [he,hw q hq] at hp'
    exact singleton_injective hp'.symm

def eligible (G : Graph n) : Finset (Fin n) :=
  univ.filter (fun v => 2 ≤ indeg G univ v)

theorem eligible_count_bound (G : Graph n) :
    (sources G).card + profile G univ 1 + (eligible G).card ≤ n := by
  let one := (univ : Finset (Fin n)).filter (fun v => indeg G univ v = 1)
  have dj1 : Disjoint (sources G) one := Finset.disjoint_left.mpr (fun v h0 h1 => by
    have z := mem_sources.mp h0
    have o := (mem_filter.mp h1).2
    exact (Nat.zero_ne_one (z.symm.trans o)))
  have dj2 : Disjoint (sources G ∪ one) (eligible G) := Finset.disjoint_left.mpr (fun v hh h2 => by
    have e := (mem_filter.mp h2).2
    rcases mem_union.mp hh with hz | ho
    · have z := mem_sources.mp hz
      omega
    · have o := (mem_filter.mp ho).2
      omega)
  have h := card_le_univ (sources G ∪ one ∪ eligible G)
  rw [card_union_of_disjoint dj2, card_union_of_disjoint dj1, Fintype.card_fin] at h
  exact h

theorem stable_avoiding {G : Graph n} (h2 : 2 ≤ (eligible G).card) (z : Fin n) :
    ∃ p, ¬ Source G p ∧ ¬ Critical G p ∧ p ≠ z := by
  by_contra hn
  push Not at hn
  let all := sources G ∪ criticals G ∪ {z}
  have h : (univ : Finset (Fin n)) ⊆ all := by
    intro i _
    by_cases hs : Source G i
    · exact mem_union_left _ (mem_union_left _ (mem_sources.mpr hs))
    by_cases hc : Critical G i
    · exact mem_union_left _ (mem_union_right _ (mem_criticals.mpr hc))
    exact mem_union_right _ (mem_singleton.mpr (hn i hs hc))
  have hl := card_le_card h
  rw [card_univ,Fintype.card_fin] at hl
  have hu : all.card ≤ (sources G).card + (criticals G).card + 1 := by
    calc
      _ ≤ (sources G ∪ criticals G).card + ({z} : Finset (Fin n)).card := card_union_le _ _
      _ ≤ _ := by
        rw [card_singleton]
        exact Nat.add_le_add_right (card_union_le _ _) _
  have hc := critical_bound G
  have hs := eligible_count_bound G
  omega


theorem source_head_false {G : Graph n} (gl : Loopless G) {v : Fin n}
    (hv : Source G v) (x : Fin n) : G x v = false := by
  by_cases hx : x = v
  · simpa only [hx] using gl v
  · exact (indeg_zero_iff.mp hv) x (mem_univ _) hx

theorem target_eligible {G : Graph n} (gl : Loopless G)
    {p v : Fin n} (_hp : Source G p) (hst : cardSources G p = (sources G).erase p)
    (he : G p v = true) : v ∈ eligible G := by
  have hvp : v ≠ p := by
    intro hv
    subst v
    rw [gl] at he
    contradiction
  have hn : ¬ Source G v := by
    intro hs
    rw [source_head_false gl hs p] at he
    contradiction
  let a := (univ : Finset (Fin n)).filter (fun x => x ≠ v ∧ G x v = true)
  have hap : p ∈ a := mem_filter.mpr ⟨mem_univ _,hvp.symm,he⟩
  have one : 0 < a.card := card_pos.mpr ⟨p,hap⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change 2 ≤ a.card
  by_contra hh
  have e1 : a.card = 1 := by omega
  have hsingle : a = {p} := by
    apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hap) ?_).symm
    simp [e1]
  have eh : indeg G (univ.erase p) v = 0 := by
    apply indeg_zero_iff.mpr
    intro x hx hxv
    apply Bool.eq_false_iff.mpr
    intro ex
    have hxa : x ∈ a := mem_filter.mpr ⟨mem_univ _,hxv,ex⟩
    rw [hsingle, mem_singleton] at hxa
    exact (mem_erase.mp hx).1 hxa
  exact hn ((card_source_iff hst hvp).mp eh)

theorem outgoing_iff_on_card {G H : Graph (n+1)} {p q : Fin (n+1)}
    (e : FIso G (univ.erase p) H (univ.erase q))
    (gp : Source G p) (hq : Source H q) (gl : Loopless G) (hl : Loopless H)
    (x : (univ.erase p : Finset (Fin (n+1)))) :
    (∃ z, G x z = true) ↔ (∃ z, H (e.val x) z = true) := by
  constructor
  · rintro ⟨z,hz⟩
    have nz : z ≠ p := fun ht => by rw [ht,source_head_false gl gp x] at hz; contradiction
    let w : (univ.erase p : Finset _) := ⟨z,mem_erase.mpr ⟨nz,mem_univ _⟩⟩
    exact ⟨_, (e.property x w).symm.trans hz⟩
  · rintro ⟨z,hz⟩
    have nz : z ≠ q := fun ht => by rw [ht,source_head_false hl hq (e.val x)] at hz; contradiction
    let w : (univ.erase q : Finset _) := ⟨z,mem_erase.mpr ⟨nz,mem_univ _⟩⟩
    refine ⟨e.val.symm w,?_⟩
    rw [e.property,Equiv.apply_symm_apply]
    exact hz

theorem twin_transfer_two {G H : Graph (n+1)} (t : TwinSources G)
    (rg : (sources G).card = 2)
    (hc : (sources G).card = (sources H).card)
    (d : SameDeck G H) (gl : Loopless G) (hl : Loopless H) : TwinSources H := by
  obtain ⟨π,hπ⟩ := d
  have mate (p : Fin (n+1)) (hp : Source G p) :
      Source H (π p) ∧ cardSources H (π p) = (sources H).erase (π p) :=
    deck_sources_matched t (by omega) hc hp (hπ p)
  have cover : (sources G).map π.toEmbedding = sources H := by
    apply eq_of_subset_of_card_le _ (by simpa using hc.ge)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_sources.mpr (mate x (mem_sources.mp hx)).1
  have lift (w : Fin (n+1)) (hw : Source H w) :
      Source G (π.symm w) ∧ cardSources H w = (sources H).erase w := by
    have hm := mem_sources.mpr hw
    rw [← cover] at hm
    obtain ⟨p,hp,ep⟩ := mem_map.mp hm
    change π p = w at ep
    subst w
    rw [Equiv.symm_apply_apply]
    exact ⟨mem_sources.mp hp,(mate p (mem_sources.mp hp)).2⟩
  have reverse (w : Fin (n+1)) : Iso (DagPathSquare.card H w) (DagPathSquare.card G (π.symm w)) := by
    simpa only [Equiv.apply_symm_apply] using iso_symm_dag (hπ (π.symm w))
  by_cases many : 2 ≤ (eligible H).card
  · intro x y hx hy z
    by_cases hz : Source H z
    · rw [source_head_false hl hz,source_head_false hl hz]
    obtain ⟨w,hw,nc,nz⟩ := stable_avoiding many z
    let p := π.symm w
    have ch : cardSources H w = sources H := by
      rw [stable_of_not_critical nc,erase_eq_of_notMem (fun h => hw (mem_sources.mp h))]
    obtain ⟨σ,hσ⟩ := reverse w
    let e := cardIso σ hσ
    have eqC : (cardSources H w).card = (cardSources G p).card := profile_iso e 0
    have gp : ¬ Source G p := by
      intro hs
      rw [ch,source_deleted_twins t (by omega) hs,card_erase_of_mem (mem_sources.mpr hs)] at eqC
      omega
    have er : (sources G).erase p = sources G :=
      erase_eq_of_notMem (fun h => gp (mem_sources.mp h))
    have cg : cardSources G p = (sources G).erase p := by
      symm
      apply eq_of_subset_of_card_le (orig_sources_survive p)
      rw [er, ← eqC, ch, hc]
    let xx : (univ.erase w : Finset _) := ⟨x,mem_erase.mpr ⟨fun h => hw (h ▸ hx),mem_univ _⟩⟩
    let yy : (univ.erase w : Finset _) := ⟨y,mem_erase.mpr ⟨fun h => hw (h ▸ hy),mem_univ _⟩⟩
    let zz : (univ.erase w : Finset _) := ⟨z,mem_erase.mpr ⟨nz.symm,mem_univ _⟩⟩
    have cc (i : (univ.erase w : Finset _)) (hi : Source H i) : Source G (e.val i) := by
      have hch : cardSources H w = (sources H).erase w := stable_of_not_critical nc
      have ea := (card_source_iff hch (mem_erase.mp i.2).1).mpr hi
      rw [indeg_iso e i] at ea
      exact (card_source_iff cg (mem_erase.mp (e.val i).2).1).mp ea
    exact (e.property xx zz).trans ((t _ _ (cc xx hx) (cc yy hy) _).trans (e.property yy zz).symm)
  · obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (sources H).card by omega)
    obtain ⟨g, gmem⟩ := card_pos.mp (show 0 < (sources G).card by omega)
    have gsource := mem_sources.mp gmem
    have active (x : Fin (n+1)) (hx : Source H x) :
        (∃ v, H x v = true) ↔ (∃ v, G g v = true) := by
      have ww : ∃ w, Source H w ∧ x ≠ w := by
        by_cases eq : a = x
        · exact ⟨b,mem_sources.mp hb,eq ▸ ab⟩
        · exact ⟨a,mem_sources.mp ha,Ne.symm eq⟩
      obtain ⟨w,hw,dxw⟩ := ww
      let p := π.symm w
      have info := lift w hw
      obtain ⟨σ,hσ⟩ := reverse w
      let e := cardIso σ hσ
      let xx : (univ.erase w : Finset _) := ⟨x,mem_erase.mpr ⟨dxw,mem_univ _⟩⟩
      have cg := source_deleted_twins t (by omega) info.1
      have hh := (card_source_iff info.2 dxw).mpr hx
      change indeg H (univ.erase w) xx = 0 at hh
      rw [indeg_iso e xx] at hh
      have gg := (card_source_iff cg (mem_erase.mp (e.val xx).2).1).mp hh
      have Hiff := outgoing_iff_on_card e hw info.1 hl gl xx
      exact Hiff.trans (⟨fun ⟨v,hv⟩ => ⟨v,(t _ _ gg gsource _).symm.trans hv⟩,
        fun ⟨v,hv⟩ => ⟨v,(t _ _ gg gsource _).trans hv⟩⟩)
    have same (x y z : Fin (n+1)) (hx : Source H x) (hy : Source H y) (hz : H x z = true) :
        H y z = true := by
      obtain ⟨v,hv⟩ := (active y hy).mpr ((active x hx).mp ⟨z,hz⟩)
      have zv := target_eligible hl hx (lift x hx).2 hz
      have vv := target_eligible hl hy (lift y hy).2 hv
      have eq : z = v := by
        by_contra diff
        exact many (one_lt_card.mpr ⟨z,zv,v,vv,diff⟩)
      simpa only [eq] using hv
    intro x y hx hy z
    cases exh : H x z
    · apply (Bool.eq_false_iff.mpr ?_).symm
      intro hv
      rw [same y x z hy hx hv] at exh
      contradiction
    · exact (same x y z hx hy exh).symm

theorem indeg_profile_at_four_with_two_sources {G H : Graph 4}
    (d : SameDeck G H) (h2 : 2 ≤ (sources G).card) :
    profile G univ 0 = profile H univ 0 := by
  let x := profile G univ
  let y := profile H univ
  have h0 : 2 ≤ x 0 := h2
  have bound (j : ℕ) (hj : 0 ≠ j) : x 0 + x j ≤ 4 := by
    let a := (univ : Finset (Fin 4)).filter (fun i => indeg G univ i = 0)
    let b := (univ : Finset (Fin 4)).filter (fun i => indeg G univ i = j)
    have hd : Disjoint a b := Finset.disjoint_left.mpr (fun _ hi h => by
      have h₀ := (mem_filter.mp hi).2
      have h₁ := (mem_filter.mp h).2
      exact hj (h₀.symm.trans h₁))
    change a.card + b.card ≤ 4
    rw [← card_union_of_disjoint hd]
    simpa using (card_le_univ (a ∪ b))
  have e (j : ℕ) : (3-j)*x j + (j+1)*x (j+1) =
      (3-j)*y j + (j+1)*y (j+1) := by
    simpa only [x,y,← profile_recurrence] using sum_card_profile d j
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have b1 := bound 1 (by decide)
  have b2 := bound 2 (by decide)
  norm_num at e0 e1 e2
  change x 0 = y 0
  omega

theorem reconstruct_at_least_two_twin_sources {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (tg : TwinSources G)
    (h2 : 2 ≤ (sources G).card) : Iso G H := by
  have hc : (sources G).card = (sources H).card := by
    by_cases he : n = 3
    · subst n
      exact indeg_profile_at_four_with_two_sources d h2
    · exact reconstruct_indeg_profile (by omega) d 0
  have hl := loopless_deck (by omega) d gl
  have th : TwinSources H := by
    by_cases h3 : 3 ≤ (sources G).card
    · exact twins_transfer tg h3 hc d hl
    · exact twin_transfer_two tg (by omega) hc d gl hl
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (sources G).card by omega)
  have gp := mem_sources.mp hp
  obtain ⟨π,hπ⟩ := d
  have eh := deck_sources_matched tg h2 hc gp (hπ p)
  exact lift_twin_card (hπ p) gp eh.1 tg th (source_deleted_twins tg h2 gp) eh.2 gl hl h2

theorem reconstruct_at_least_two_twin_sinks {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (tg : TwinSources (transpose G))
    (h2 : 2 ≤ (sources (transpose G)).card) : Iso G H :=
  transpose_iso (reconstruct_at_least_two_twin_sources hn (transpose_deck d) gl tg h2)

theorem twin_source_sharp_at_three :
    Loopless forkIn ∧ TwinSources forkIn ∧ 2 ≤ (sources forkIn).card ∧
    SameDeck forkIn forkOut ∧ ¬ Iso forkIn forkOut := by
  obtain ⟨hl,_,h₂,d,no⟩ := complete_source_sharp_at_three
  exact ⟨hl,by unfold TwinSources; decide,h₂,d,no⟩

#print axioms twin_source_sharp_at_three
#print axioms reconstruct_at_least_two_twin_sources
#print axioms reconstruct_at_least_two_twin_sinks

end DagSourceTwinsTwo
