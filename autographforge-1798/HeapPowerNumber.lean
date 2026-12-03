import HeapTree
import PowerBurn

namespace HeapPower
open Finset SimpleGraph PowerBurn
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

def bottom {m : ℕ} (i : Fin m) : V m :=
  atLabel (m+i.val) (by have h := i.isLt; omega) (by have h := i.isLt; omega)
def leaf {m : ℕ} (i : Fin m) (b : Bool) : V m :=
  atLabel (2*(m+i.val)+b.toNat) (by have h := i.isLt; omega) (by
    have h := i.isLt
    cases b <;> simp <;> omega)

@[simp] theorem bottom_label {m : ℕ} (i : Fin m) : label (bottom i)=m+i.val := label_atLabel
@[simp] theorem leaf_label {m : ℕ} (i : Fin m) (b : Bool) :
    label (leaf i b)=2*(m+i.val)+b.toNat := label_atLabel

theorem leaf_adj {m : ℕ} (i : Fin m) (b : Bool) : (heap m).Adj (bottom i) (leaf i b) := by
  apply adj_iff.mpr
  cases b <;> simp

private theorem only_parent {m : ℕ} {u : V m} (i : Fin m) (b : Bool)
    (adj : (heap m).Adj u (leaf i b)) : u=bottom i := by
  apply label_inj
  change (label u/2=label (leaf i b) ∨ label (leaf i b)/2=label u) at adj
  simp only [leaf_label,bottom_label] at adj ⊢
  have hu := label_cap u
  cases b <;> simp at adj <;> omega

private theorem missed_pair {m : ℕ} (i : Fin m) (S : Finset (V m))
    (hb : bottom i∉S) (hl : ∀ b,leaf i b∉S) :
    ∀ t b,¬Observed (heap m) S t (leaf i b) := by
  intro t
  induction t with
  | zero =>
    intro b h
    rcases h with h|⟨u,hu,adj⟩
    · exact hl b h
    · exact hb (only_parent i b adj ▸ hu)
  | succ t ih =>
    intro b h
    rcases h with h|⟨u,_,adj,unique⟩
    · exact ih b h
    · have eu := only_parent i b adj
      subst u
      have bad := unique (leaf i (!b)) (leaf_adj i (!b)) (ih (!b))
      have labels := congrArg label bad
      simp only [leaf_label] at labels
      cases b <;> simp at labels

def owner {m : ℕ} (v : V m) : ℕ := if label v<2*m then label v else label v/2

private theorem owner_bottom {m : ℕ} (i : Fin m) : owner (bottom i)=m+i.val := by
  unfold owner
  rw [bottom_label,if_pos (by have h := i.isLt; omega)]
private theorem owner_leaf {m : ℕ} (i : Fin m) (b : Bool) : owner (leaf i b)=m+i.val := by
  unfold owner
  rw [leaf_label,if_neg (by omega)]
  cases b <;> simp <;> omega

theorem power_lower {m : ℕ} {S : Finset (V m)} (hs : PowerDominates (heap m) S) :
    m≤S.card := by
  have hit (i : Fin m) : ∃ v : S,owner v.val=m+i.val := by
    by_contra! h
    have p : bottom i∉S := fun e=>h ⟨bottom i,e⟩ (owner_bottom i)
    have q (b : Bool) : leaf i b∉S := fun e=>h ⟨leaf i b,e⟩ (owner_leaf i b)
    obtain ⟨t,ht⟩ := hs (leaf i true)
    exact missed_pair i S p q t true ht
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j e
    have p := hf i
    have q := hf j
    rw [e] at p
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj

def seeds (m : ℕ) : Finset (V m) := univ.image bottom

theorem seeds_card (m : ℕ) : (seeds m).card=m := by
  have inj : Function.Injective (@bottom m) := by
    intro a b e
    have h := congrArg label e
    simp only [bottom_label] at h
    exact Fin.ext (by omega)
  unfold seeds
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]

private theorem seed_labels {m : ℕ} (v : V m) (lo : m≤label v) (hi : label v<2*m) :
    v∈seeds m := by
  let i : Fin m := ⟨label v-m,by omega⟩
  apply mem_image.mpr
  refine ⟨i,mem_univ _,label_inj ?_⟩
  rw [bottom_label]
  dsimp [i]
  omega

private theorem immediate {m : ℕ} (v : V m) (lo : m≤label v) : Observed (heap m) (seeds m) 0 v := by
  by_cases hi : label v<2*m
  · exact Or.inl (seed_labels v lo hi)
  · have vpos := label_pos v
    have vc := label_cap v
    let w : V m := atLabel (label v/2) (by omega) (by omega)
    have b : label w=label v/2 := label_atLabel
    exact Or.inr ⟨w,seed_labels w (by omega) (by omega),Or.inr b.symm⟩

private theorem observed_le {W : Type*} [DecidableEq W] {J : SimpleGraph W} {S : Finset W}
    {v : W} {t k : ℕ} (le : t≤k) (yes : Observed J S t v) : Observed J S k v := by
  induction le with
  | refl => exact yes
  | step _ ih => exact Or.inl ih

theorem seeds_power (m : ℕ) : PowerDominates (heap m) (seeds m) := by
  have step (n : ℕ) : ∀ v : V m,4*m-label v=n → ∃ t,Observed (heap m) (seeds m) t v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v eq
      by_cases hV : m≤label v
      · exact ⟨0,immediate v hV⟩
      have lo := label_pos v
      have hi := label_cap v
      let c : V m := atLabel (2*label v) (by omega) (by omega)
      let l : V m := atLabel (4*label v) (by omega) (by omega)
      let r : V m := atLabel (4*label v+1) (by omega) (by omega)
      have lc : label c=2*label v := label_atLabel
      have ll : label l=4*label v := label_atLabel
      have lr : label r=4*label v+1 := label_atLabel
      obtain ⟨tc,oc⟩ := ih (4*m-label c) (by omega) c rfl
      obtain ⟨tl,ol⟩ := ih (4*m-label l) (by omega) l rfl
      obtain ⟨tr,or'⟩ := ih (4*m-label r) (by omega) r rfl
      let t := max tc (max tl tr)
      have oc' := observed_le (k:=t) (by dsimp [t]; omega) oc
      have ol' := observed_le (k:=t) (by dsimp [t]; omega) ol
      have or'' := observed_le (k:=t) (by dsimp [t]; omega) or'
      refine ⟨t+1,?_⟩
      exact Or.inr ⟨c,oc',adj_iff.mpr (Or.inl (by omega)),fun w edge unseen=>by
        rcases adj_iff.mp edge with a|a|a
        · exact label_inj (by omega)
        · have b : w=l := label_inj (by omega)
          exact (unseen (b.symm ▸ ol')).elim
        · have b : w=r := label_inj (by omega)
          exact (unseen (b.symm ▸ or'')).elim⟩
  intro v
  exact step (4*m-label v) v rfl

noncomputable def powerNumber (m : ℕ) : ℕ :=
  sInf {n | ∃ S : Finset (V m),S.card=n ∧ PowerDominates (heap m) S}

theorem power_exact (m : ℕ) : powerNumber m=m := by
  let P : Set ℕ := {n | ∃ S : Finset (V m),S.card=n ∧ PowerDominates (heap m) S}
  have h : m∈P := ⟨seeds m,seeds_card m,seeds_power m⟩
  apply le_antisymm (Nat.sInf_le h)
  obtain ⟨U,card,yes⟩ := Nat.sInf_mem (s:=P) ⟨m,h⟩
  exact card ▸ power_lower yes

#print axioms power_exact
end HeapPower
