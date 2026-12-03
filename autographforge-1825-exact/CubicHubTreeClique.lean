import CubicHubTreeDegrees

namespace CubicHubTreeModel
open Finset SimpleGraph
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

private theorem triHub_inj {t : ℕ} (c : Fin t) : Function.Injective (triHub c) := by
  intro a b h
  fin_cases a <;> fin_cases b
  all_goals try rfl
  all_goals simp [triHub] at h
  all_goals
    have e := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_succ] at e
    omega

private theorem no_hub_triangle {t : ℕ} (h : Hub t) {a b : V t}
    (ha : (G t).Adj (.inl h) a) (hb : (G t).Adj (.inl h) b) :
    ¬(G t).Adj a b := by
  rcases a with a|⟨a,p⟩|⟨a,p⟩ <;> rcases b with b|⟨b,q⟩|⟨b,q⟩
  all_goals try exact ha.elim
  all_goals try exact hb.elim
  · rintro ⟨eq,ne⟩
    subst b
    have ap : h=triHub a p := ha
    have bq : h=triHub a q := hb
    exact ne (triHub_inj a (ap.symm.trans bq))
  · exact id
  · exact id
  · intro ar
    have e : p=2 := ha.2
    have e' : q=2 := hb.2
    exact ar.2.1 (e.trans e'.symm)

def baseCap : Fin 9↪Fin 28 :=
  ⟨fun x=>⟨x.val+1,by have := x.isLt; omega⟩,fun _ _ e=>Fin.ext (by
    have h := congrArg Fin.val e
    change _+1=_+1 at h
    omega)⟩

private theorem cap_forward : ∀ a b,cap.Adj a b→
    CubicCoverMatchingCounterexample.G.Adj (baseCap a) (baseCap b) := by
  intro a
  fin_cases a <;> decide +kernel

private theorem cap_k4free : cap.CliqueFree 4 := by
  intro S h
  have clique : CubicCoverMatchingCounterexample.G.IsNClique 4 (S.map baseCap) := by
    refine ⟨?_,by rw [card_map,h.card_eq]⟩
    intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    exact cap_forward _ _ (h.isClique hx hy (fun e=>ne (congrArg baseCap e)))
  exact CubicCoverMatchingCounterexample.k4free (S.map baseCap) clique

theorem k4free (t : ℕ) : (G t).CliqueFree 4 := by
  classical
  intro S h
  have nohub (z : Hub t) : (.inl z : V t)∉S := by
    intro mem
    have pos : 1<(S.erase (.inl z)).card := by rw [card_erase_of_mem mem,h.card_eq]; decide
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp pos
    have x := mem_erase.mp ha
    have y := mem_erase.mp hb
    exact no_hub_triangle z (h.isClique mem x.2 x.1.symm) (h.isClique mem y.2 y.1.symm)
      (h.isClique x.2 y.2 ne)
  obtain ⟨v,vS⟩ := card_pos.mp (by rw [h.card_eq]; decide : 0<S.card)
  rcases v with h'|⟨c,p⟩|⟨c,p⟩
  · exact nohub h' vS
  · let T := univ.map (triEmbed c)
    have sub : S⊆T := by
      intro w wS
      by_cases e : w=tri c p
      · exact mem_map.mpr ⟨p,mem_univ _,e.symm⟩
      · have ad := h.isClique vS wS (Ne.symm e)
        rcases w with z|⟨z,q⟩|⟨z,q⟩
        · exact (nohub z wS).elim
        · have q' : c=z := ad.1
          subst z
          exact mem_map.mpr ⟨q,mem_univ _,rfl⟩
        · exact ad.elim
    have u := card_le_card sub
    change S.card≤(univ.map (triEmbed c)).card at u
    rw [h.card_eq,card_map,card_univ,Fintype.card_fin] at u
    omega
  · let T := univ.filter (fun q : Fin 9=>leaf c q∈S)
    have eq : T.map (leafEmbed c)=S := by
      ext w
      constructor
      · intro e
        obtain ⟨q,m,rfl⟩ := mem_map.mp e
        exact (mem_filter.mp m).2
      · intro wS
        by_cases e : w=leaf c p
        · exact mem_map.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,e ▸ wS⟩,e.symm⟩
        · have ad := h.isClique vS wS (Ne.symm e)
          rcases w with z|⟨z,q⟩|⟨z,q⟩
          · exact (nohub z wS).elim
          · exact ad.elim
          · have q' : c=z := ad.1
            subst z
            exact mem_map.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,wS⟩,rfl⟩
    have th : T.card=4 := by
      simpa only [card_map] using (congrArg Finset.card eq).trans h.card_eq
    have tc : cap.IsNClique 4 T := by
      refine ⟨?_,th⟩
      intro a ha b hb ne
      have a' := (mem_filter.mp ha).2
      have b' := (mem_filter.mp hb).2
      exact (h.isClique a' b' (fun e=>ne ((leafEmbed c).injective e))).2
    exact cap_k4free T tc

#print axioms k4free
end CubicHubTreeModel
