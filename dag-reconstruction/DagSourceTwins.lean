import DagSourceLayer

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer

namespace DagSourceTwins

def TwinSources (G : Graph n) : Prop :=
  ∀ a b : Fin n, Source G a → Source G b → ∀ x, G a x = G b x

def cardSources (G : Graph n) (p : Fin n) : Finset (Fin n) :=
  (univ.erase p).filter (fun i => indeg G (univ.erase p) i = 0)

theorem orig_sources_survive {G : Graph n} (p : Fin n) :
    (sources G).erase p ⊆ cardSources G p := by
  intro i hi
  have hs := mem_erase.mp hi
  have hz := indeg_zero_iff.mp (mem_sources.mp hs.2)
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨hs.1,mem_univ _⟩,
    indeg_zero_iff.mpr (fun v _ hv => hz v (mem_univ _) hv)⟩

theorem source_deleted_twins {G : Graph n} (t : TwinSources G)
    (h2 : 2 ≤ (sources G).card) {p : Fin n} (hp : Source G p) :
    cardSources G p = (sources G).erase p := by
  apply Subset.antisymm _ (orig_sources_survive p)
  intro i hi
  have hip := (mem_erase.mp (mem_filter.mp hi).1).1
  have anti := indeg_zero_iff.mp (mem_filter.mp hi).2
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (sources G).card by omega)
  have hq : ∃ q, Source G q ∧ q ≠ p := by
    by_cases e : u = p
    · exact ⟨v,mem_sources.mp hv,e ▸ huv.symm⟩
    · exact ⟨u,mem_sources.mp hu,e⟩
  obtain ⟨q,hq,hqp⟩ := hq
  apply mem_erase.mpr
  refine ⟨hip,mem_sources.mpr (indeg_zero_iff.mpr fun x _ hxi => ?_)⟩
  by_cases hxp : x = p
  · subst x
    rw [t p q hp hq]
    by_cases hqi : q = i
    · subst i
      exact (indeg_zero_iff.mp hq) p (mem_univ _) hqp.symm |> (fun hpq => (t p q hp hq q).symm.trans hpq)
    · exact anti q (mem_erase.mpr ⟨hqp,mem_univ _⟩) hqi
  · exact anti x (mem_erase.mpr ⟨hxp,mem_univ _⟩) hxi

theorem deck_sources_matched {G H : Graph (n+1)}
    (t : TwinSources G) (h2 : 2 ≤ (sources G).card)
    (hc : (sources G).card = (sources H).card)
    {p q : Fin (n+1)} (hp : Source G p)
    (eq : Iso (DagPathSquare.card G p) (DagPathSquare.card H q)) :
    Source H q ∧ cardSources H q = (sources H).erase q := by
  obtain ⟨σ,hσ⟩ := eq
  have hcard : (cardSources G p).card = (cardSources H q).card :=
    profile_iso (cardIso σ hσ) 0
  rw [source_deleted_twins t h2 hp, card_erase_of_mem (mem_sources.mpr hp), hc] at hcard
  have hint := card_le_card (orig_sources_survive (G := H) q)
  have hpos : 0 < (sources H).card := by omega
  have hs : q ∈ sources H := by
    by_contra ne
    rw [erase_eq_of_notMem ne] at hint
    omega
  refine ⟨mem_sources.mp hs, (eq_of_subset_of_card_le (orig_sources_survive q) ?_).symm⟩
  rw [card_erase_of_mem hs, hcard]

theorem card_source_iff {G : Graph n} {p x : Fin n}
    (hp : cardSources G p = (sources G).erase p) (hxp : x ≠ p) :
    indeg G (univ.erase p) x = 0 ↔ Source G x := by
  have h : x ∈ cardSources G p ↔ x ∈ (sources G).erase p := by rw [hp]
  simpa [cardSources, hxp, mem_sources] using h

theorem twins_transfer {G H : Graph (n+1)} (t : TwinSources G)
    (h3 : 3 ≤ (sources G).card)
    (hc : (sources G).card = (sources H).card)
    (d : SameDeck G H) (hl : Loopless H) : TwinSources H := by
  obtain ⟨π,hπ⟩ := d
  have mate (p : Fin (n+1)) (hp : Source G p) :
      Source H (π p) ∧ cardSources H (π p) = (sources H).erase (π p) :=
    deck_sources_matched t (by omega) hc hp (hπ p)
  have cover : (sources G).map π.toEmbedding = sources H := by
    apply eq_of_subset_of_card_le _ (by simpa using hc.ge)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_sources.mpr (mate x (mem_sources.mp hx)).1
  intro x y hx hy z
  by_cases hz : Source H z
  · have edge (v : Fin (n+1)) : H v z = false := by
      by_cases hv : v = z
      · simpa only [hv] using hl z
      · exact (indeg_zero_iff.mp hz) v (mem_univ _) hv
    rw [edge,edge]
  obtain ⟨w, hw, wx, wy⟩ : ∃ w ∈ sources H, w ≠ x ∧ w ≠ y := by
    by_contra h
    push Not at h
    have hsub : sources H ⊆ {x,y} := by
      intro v hv
      by_cases ex : v = x
      · exact mem_insert.mpr (Or.inl ex)
      · exact mem_insert_of_mem (mem_singleton.mpr (h v hv ex))
    have hle := card_le_card hsub
    have hh : ({x,y} : Finset (Fin (n+1))).card ≤ 2 := by
      calc
        _ ≤ ({y} : Finset (Fin (n+1))).card + 1 := card_insert_le _ _
        _ = 2 := by simp
    omega
  have wz : z ≠ w := fun ht => hz (ht ▸ mem_sources.mp hw)
  rw [← cover] at hw
  obtain ⟨p,hp,ep⟩ := mem_map.mp hw
  change π p = w at ep
  subst w
  have gp := mem_sources.mp hp
  have cg := source_deleted_twins t (by omega) gp
  have ch := (mate p gp).2
  obtain ⟨σ,hσ⟩ := iso_symm_dag (hπ p)
  let e := cardIso σ hσ
  let xx : (univ.erase (π p) : Finset _) := ⟨x,mem_erase.mpr ⟨wx.symm,mem_univ _⟩⟩
  let yy : (univ.erase (π p) : Finset _) := ⟨y,mem_erase.mpr ⟨wy.symm,mem_univ _⟩⟩
  let zz : (univ.erase (π p) : Finset _) := ⟨z,mem_erase.mpr ⟨wz,mem_univ _⟩⟩
  have cc (i : (univ.erase (π p) : Finset _)) :
      Source H i → Source G (e.val i) := by
    intro hi
    have ea := (card_source_iff ch (mem_erase.mp i.2).1).mpr hi
    rw [indeg_iso e i] at ea
    exact (card_source_iff cg (mem_erase.mp (e.val i).2).1).mp ea
  exact (e.property xx zz).trans ((t _ _ (cc xx hx) (cc yy hy) _).trans (e.property yy zz).symm)

theorem lift_twin_card {G H : Graph (n+1)} {p q : Fin (n+1)}
    (eq : Iso (DagPathSquare.card G p) (DagPathSquare.card H q))
    (gp : Source G p) (hq : Source H q)
    (tg : TwinSources G) (th : TwinSources H)
    (cg : cardSources G p = (sources G).erase p)
    (ch : cardSources H q = (sources H).erase q)
    (gl : Loopless G) (hl : Loopless H) (hg2 : 2 ≤ (sources G).card) : Iso G H := by
  obtain ⟨σ,hσ⟩ := eq
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
      ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p = q := by simp [τ]
  have hs (i : Fin n) : τ (p.succAbove i) = q.succAbove (σ i) := by simp [τ]
  have tt (i : Fin n) : Source G (p.succAbove i) ↔ Source H (q.succAbove (σ i)) := by
    have he := indeg_iso (cardIso σ hσ) (eraseEquiv p i)
    have he' : indeg G (univ.erase p) (p.succAbove i) =
        indeg H (univ.erase q) (q.succAbove (σ i)) := by simpa [cardIso] using he
    rw [← card_source_iff cg (Fin.succAbove_ne p i),
      ← card_source_iff ch (Fin.succAbove_ne q _), he']
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (sources G).card by omega)
  have ex : ∃ r, Source G r ∧ r ≠ p := by
    by_cases e : a = p
    · exact ⟨b,mem_sources.mp hb,e ▸ hab.symm⟩
    · exact ⟨a,mem_sources.mp ha,e⟩
  obtain ⟨r,gr,rp⟩ := ex
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq rp
  have hr := (tt k).mp gr
  refine ⟨τ, fun i j => ?_⟩
  by_cases hip : i = p <;> by_cases hjp : j = p
  · subst i
    subst j
    rw [h₀,gl,hl]
  · subst i
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp
    rw [h₀,hs,tg p _ gp gr,th q _ hq hr]
    exact hσ k j
  · subst j
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip
    rw [h₀,hs,(indeg_zero_iff.mp gp) _ (mem_univ _) (Fin.succAbove_ne p i),
      (indeg_zero_iff.mp hq) _ (mem_univ _) (Fin.succAbove_ne q (σ i))]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hip
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hjp
    rw [hs,hs]
    exact hσ i j

/-- At least three sources with identical outgoing neighborhoods suffice, even
when those neighborhoods omit some non-sources and the residual may be cyclic. -/
theorem reconstruct_twin_sources {G H : Graph (n+1)} (hn : 4 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (tg : TwinSources G)
    (h3 : 3 ≤ (sources G).card) : Iso G H := by
  have hc : (sources G).card = (sources H).card := reconstruct_indeg_profile hn d 0
  have hl := loopless_deck (by omega) d gl
  have th := twins_transfer tg h3 hc d hl
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (sources G).card by omega)
  have gp := mem_sources.mp hp
  obtain ⟨π,hπ⟩ := d
  have eh := deck_sources_matched tg (by omega) hc gp (hπ p)
  exact lift_twin_card (hπ p) gp eh.1 tg th (source_deleted_twins tg (by omega) gp)
    eh.2 gl hl (by omega)

theorem reconstruct_twin_sinks {G H : Graph (n+1)} (hn : 4 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (tg : TwinSources (transpose G))
    (h3 : 3 ≤ (sources (transpose G)).card) : Iso G H :=
  transpose_iso (reconstruct_twin_sources hn (transpose_deck d) gl tg h3)

#print axioms reconstruct_twin_sources
#print axioms reconstruct_twin_sinks

end DagSourceTwins
