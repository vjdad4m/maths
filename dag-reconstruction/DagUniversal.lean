import DagPathSquare
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.EquivFin

open Finset
open DagPathSquare

namespace DagUniversal

set_option linter.unusedSectionVars false

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def Root (G : α → α → Bool) (s : Finset α) (u : α) : Prop :=
  u ∈ s ∧ G u u = false ∧
    ∀ v ∈ s, v ≠ u → G u v = true ∧ G v u = false

def NoRoot (G : α → α → Bool) (s : Finset α) : Prop := ∀ u, ¬ Root G s u

def FEmbed (G : α → α → Bool) (s : Finset α) (H : β → β → Bool) (t : Finset β) :=
  {e : s ↪ t // ∀ i j : s, G i j = H (e i) (e j)}

def FIso (G : α → α → Bool) (s : Finset α) (H : β → β → Bool) (t : Finset β) :=
  {e : s ≃ t // ∀ i j : s, G i j = H (e i) (e j)}

theorem root_restrict {G : α → α → Bool} {s t : Finset α} {u : α}
    (hr : Root G s u) (hst : t ⊆ s) (hut : u ∈ t) : Root G t u :=
  ⟨hut, hr.2.1, fun v hv => hr.2.2 v (hst hv)⟩

inductive Shell (G : α → α → Bool) : ℕ → Finset α → Finset α → Prop
  | base (s) : Shell G 0 s s
  | step {k s c u} (hr : Root G s u) (h : Shell G k (s.erase u) c) :
      Shell G (k+1) s c

theorem exists_core (G : α → α → Bool) (s : Finset α) :
    ∃ k c, Shell G k s c ∧ NoRoot G c := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  have stepGoal : ∃ k c, Shell G k s c ∧ NoRoot G c := by
    by_cases h : NoRoot G s
    · exact ⟨0, s, Shell.base _, h⟩
    · unfold NoRoot at h
      push Not at h
      obtain ⟨u, hu⟩ := h
      obtain ⟨k,c,hc,hn⟩ := ih (s.erase u) (erase_ssubset hu.1)
      exact ⟨k+1,c,Shell.step hu hc,hn⟩
  exact stepGoal

theorem shell_subset {G : α → α → Bool} {k s c} (h : Shell G k s c) : c ⊆ s := by
  induction h with
  | base => exact Subset.rfl
  | step _ _ ih => exact ih.trans (erase_subset _ _)

theorem shell_card {G : α → α → Bool} {k s c} (h : Shell G k s c) :
    c.card + k = s.card := by
  induction h with
  | base => simp
  | step hr _ ih =>
    rw [← Nat.add_assoc, ih, card_erase_of_mem hr.1]
    have := card_pos.mpr ⟨_, hr.1⟩
    omega

theorem noRoot_subset_core {G : α → α → Bool} {k s c t}
    (h : Shell G k s c) (ht : t ⊆ s) (hn : NoRoot G t) : t ⊆ c := by
  induction h with
  | base => exact ht
  | step hr _ ih =>
    apply ih
    intro v hv
    apply mem_erase.mpr
    refine ⟨?_, ht hv⟩
    intro he
    subst v
    exact hn _ (root_restrict hr ht hv)

noncomputable def attachRoot {G : α → α → Bool} {H : β → β → Bool}
    {s : Finset α} {t : Finset β} {a b}
    (ha : Root G s a) (hb : Root H t b)
    (e : FIso G (s.erase a) H (t.erase b)) : FIso G s H t := by
  let f : s → t := fun x =>
    if hx : (x : α) = a then ⟨b, hb.1⟩ else
      let z := e.val ⟨x, mem_erase.mpr ⟨hx, x.2⟩⟩
      ⟨z, (mem_erase.mp z.2).2⟩
  let g : t → s := fun y =>
    if hy : (y : β) = b then ⟨a, ha.1⟩ else
      let z := e.val.symm ⟨y, mem_erase.mpr ⟨hy, y.2⟩⟩
      ⟨z, (mem_erase.mp z.2).2⟩
  have fi (x : s) : g (f x) = x := by
    by_cases hx : (x : α) = a
    · simpa [f, g, hx] using (Subtype.ext hx.symm : (⟨a,ha.1⟩ : s) = x)
    · let z := e.val ⟨x, mem_erase.mpr ⟨hx,x.2⟩⟩
      have hz : (z : β) ≠ b := (mem_erase.mp z.2).1
      apply Subtype.ext
      have hfx : (f x : β) = (z : β) := by simp [f,hx,z]
      have hfb : (f x : β) ≠ b := hfx.trans_ne hz
      simp only [g,dif_neg hfb]
      have he : (⟨(f x : β),mem_erase.mpr ⟨hfb,(f x).2⟩⟩ : t.erase b) = z := Subtype.ext hfx
      rw [he]
      simp [z]
  have gi (y : t) : f (g y) = y := by
    by_cases hy : (y : β) = b
    · simpa [f, g, hy] using (Subtype.ext hy.symm : (⟨b,hb.1⟩ : t) = y)
    · let z := e.val.symm ⟨y, mem_erase.mpr ⟨hy,y.2⟩⟩
      have hz : (z : α) ≠ a := (mem_erase.mp z.2).1
      apply Subtype.ext
      have hgy : (g y : α) = (z : α) := by simp [g,hy,z]
      have hga : (g y : α) ≠ a := hgy.trans_ne hz
      simp only [f,dif_neg hga]
      have he : (⟨(g y : α),mem_erase.mpr ⟨hga,(g y).2⟩⟩ : s.erase a) = z := Subtype.ext hgy
      rw [he]
      simp [z]
  refine ⟨⟨f,g,fi,gi⟩, fun i j => ?_⟩
  change G i j = H (f i) (f j)
  by_cases hi : (i : α) = a <;> by_cases hj : (j : α) = a
  · simp [f, hi, hj, ha.2.1, hb.2.1]
  · let z := e.val ⟨j, mem_erase.mpr ⟨hj,j.2⟩⟩
    have hz := (mem_erase.mp z.2).1
    simpa [f, hi, hj, ha.2.2 j j.2 hj |>.1] using (hb.2.2 z (mem_erase.mp z.2).2 hz).1.symm
  · let z := e.val ⟨i, mem_erase.mpr ⟨hi,i.2⟩⟩
    have hz := (mem_erase.mp z.2).1
    simpa [f, hi, hj, ha.2.2 i i.2 hi |>.2] using (hb.2.2 z (mem_erase.mp z.2).2 hz).2.symm
  · simpa [f, hi, hj] using e.property ⟨i,mem_erase.mpr ⟨hi,i.2⟩⟩ ⟨j,mem_erase.mpr ⟨hj,j.2⟩⟩

theorem lift_shells {G : α → α → Bool} {H : β → β → Bool}
    {k s c t d} (hg : Shell G k s c) (hh : Shell H k t d)
    (e : FIso G c H d) : Nonempty (FIso G s H t) := by
  classical
  induction hg generalizing t with
  | base => cases hh; exact ⟨e⟩
  | step ha _ ih =>
    cases hh with
    | step hb hs =>
      obtain ⟨f⟩ := ih hs e
      exact ⟨attachRoot ha hb f⟩


noncomputable def imageIntoCore {G : α → α → Bool} {H : β → β → Bool}
    {s : Finset α} {t c : Finset β} {k}
    (hn : NoRoot G s) (hc : Shell H k t c) (e : FEmbed G s H t) :
    FEmbed G s H c := by
  let f : s ↪ β := e.val.trans (⟨Subtype.val, Subtype.val_injective⟩ : t ↪ β)
  let im := s.attach.map f
  have hi : ∀ x, x ∈ im ↔ ∃ a : s, f a = x := by
    intro x
    simp [im]
  have hit : im ⊆ t := by
    intro x hx
    obtain ⟨v, rfl⟩ := (hi x).mp hx
    exact (e.val v).2
  have no : NoRoot H im := by
    intro x hx
    obtain ⟨v, hv⟩ := (hi x).mp hx.1
    apply hn v
    refine ⟨v.2, ?_, ?_⟩
    · rw [e.property v v]
      change H (f v) (f v) = false
      rw [hv]
      exact hx.2.1
    · intro u hu hne
      let w : s := ⟨u,hu⟩
      have hw : f w ∈ im := (hi _).mpr ⟨w,rfl⟩
      have hne' : f w ≠ x := by
        intro he
        exact hne (congrArg Subtype.val (f.injective (he.trans hv.symm)))
      change G v w = true ∧ G w v = false
      rw [e.property v w, e.property w v]
      change H (f v) (f w) = true ∧ H (f w) (f v) = false
      rw [hv]
      exact hx.2.2 _ hw hne'
  have hic : im ⊆ c := noRoot_subset_core hc hit no
  exact ⟨⟨fun v => ⟨f v, hic ((hi _).mpr ⟨v,rfl⟩)⟩,
    fun _ _ he => f.injective (congrArg (fun x : c => (x : β)) he)⟩, e.property⟩

theorem iso_of_core_embeds {G : α → α → Bool} {H : β → β → Bool}
    {s c : Finset α} {t d : Finset β} {k l}
    (hg : Shell G k s c) (hh : Shell H l t d)
    (hs : s.card = t.card) (eg : FEmbed G c H d) (eh : FEmbed H d G c) :
    Nonempty (FIso G s H t) := by
  classical
  have hcard : c.card = d.card := by
    have a := Fintype.card_le_of_injective eg.val eg.val.injective
    have b := Fintype.card_le_of_injective eh.val eh.val.injective
    simpa using Nat.le_antisymm a b
  have hkl : k = l := by
    have a := shell_card hg
    have b := shell_card hh
    omega
  subst l
  have he : Function.Bijective eg.val := (Fintype.bijective_iff_injective_and_card eg.val).mpr
    ⟨eg.val.injective, by simpa using hcard⟩
  exact lift_shells hg hh ⟨Equiv.ofBijective eg.val he, eg.property⟩


noncomputable def eraseEquiv (p : Fin (n+1)) :
    Fin n ≃ (univ.erase p : Finset (Fin (n+1))) :=
  (finSuccAboveEquiv p).trans (Equiv.subtypeEquivRight (by simp))

@[simp] theorem eraseEquiv_coe (p : Fin (n+1)) (i : Fin n) :
    ((eraseEquiv p i : (univ.erase p : Finset (Fin (n+1)))) : Fin (n+1)) =
    p.succAbove i := rfl

noncomputable def cardIso {G H : Graph (n+1)} {p q : Fin (n+1)}
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i j, card G p i j = card H q (σ i) (σ j)) :
    FIso G (univ.erase p) H (univ.erase q) := by
  refine ⟨(eraseEquiv p).symm.trans (σ.trans (eraseEquiv q)), fun i j => ?_⟩
  have he := hσ ((eraseEquiv p).symm i) ((eraseEquiv p).symm j)
  have hp (a : (univ.erase p : Finset _)) : p.succAbove ((eraseEquiv p).symm a) = a := by
    rw [← eraseEquiv_coe, Equiv.apply_symm_apply]
  simpa only [DagPathSquare.card, hp, Equiv.trans_apply, eraseEquiv_coe] using he

noncomputable def embedCard {G H : Graph (n+1)} {c : Finset (Fin (n+1))}
    {p q : Fin (n+1)} (hpc : p ∉ c) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, card G p i j = card H q (σ i) (σ j)) :
    FEmbed G c H univ := by
  let e := cardIso σ hσ
  let f : c ↪ (univ.erase p : Finset _) :=
    ⟨fun v => ⟨v, mem_erase.mpr ⟨fun he => hpc (he ▸ v.2), mem_univ _⟩⟩,
      fun _ _ he => Subtype.ext (congrArg (fun x : (univ.erase p : Finset _) => (x : Fin (n+1))) he)⟩
  let g : (univ.erase q : Finset _) ↪ (univ : Finset (Fin (n+1))) :=
    ⟨fun v => ⟨v, mem_univ _⟩,
      fun _ _ he => Subtype.ext (congrArg (fun x : (univ : Finset _) => (x : Fin (n+1))) he)⟩
  exact ⟨(f.trans e.val.toEmbedding).trans g, fun i j => e.property (f i) (f j)⟩

theorem reconstruct_of_roots {G H : Graph (n+1)}
    (ds : SameDeck G H) {u v : Fin (n+1)}
    (gu : Root G univ u) (hv : Root H univ v) : Iso G H := by
  obtain ⟨_,c,hc,nc⟩ := exists_core G (univ.erase u)
  obtain ⟨_,d,hd,nd⟩ := exists_core H (univ.erase v)
  have guc : u ∉ c := fun hu => (mem_erase.mp (shell_subset hc hu)).1 rfl
  have hvd : v ∉ d := fun hv => (mem_erase.mp (shell_subset hd hv)).1 rfl
  have Hs := Shell.step hv hd
  have Gs := Shell.step gu hc
  obtain ⟨π, hπ⟩ := ds
  obtain ⟨σ,hσ⟩ := hπ u
  obtain ⟨ρ,hρ⟩ := hπ (π.symm v)
  rw [Equiv.apply_symm_apply] at hρ
  have hρ' : ∀ i j, card H v i j = card G (π.symm v) (ρ.symm i) (ρ.symm j) := by
    intro i j
    simpa using (hρ (ρ.symm i) (ρ.symm j)).symm
  obtain ⟨e⟩ := iso_of_core_embeds Gs Hs rfl
    (imageIntoCore nc Hs (embedCard guc σ hσ))
    (imageIntoCore nd Gs (embedCard hvd ρ.symm hρ'))
  let z : Fin (n+1) ≃ (univ : Finset (Fin (n+1))) :=
    ⟨fun v => ⟨v,mem_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  exact ⟨(z.trans e.val).trans z.symm, fun i j => e.property (z i) (z j)⟩


theorem transferRoot {G : α → α → Bool} {H : β → β → Bool}
    {s : Finset α} {t : Finset β}
    (e : FIso G s H t) {a : α} (r : Root G s a) :
    Root H t (e.val ⟨a,r.1⟩ : β) := by
  let av : s := ⟨a,r.1⟩
  have hloop := e.property av av
  refine ⟨(e.val av).2, hloop.symm.trans r.2.1, fun b hb hba => ?_⟩
  let bv : t := ⟨b,hb⟩
  let x : s := e.val.symm bv
  have hx : e.val x = bv := e.val.apply_symm_apply bv
  have hne : (x : α) ≠ a := by
    intro he
    have ex : x = av := Subtype.ext he
    exact hba (congrArg (fun w : t => (w : β)) (hx.symm.trans (congrArg e.val ex)))
  have ea := e.property av x
  have eb := e.property x av
  rw [hx] at ea eb
  exact ⟨ea.symm.trans (r.2.2 x x.2 hne).1, eb.symm.trans (r.2.2 x x.2 hne).2⟩

theorem glueRoot {G : Graph n} {p q u : Fin n} (hpq : p ≠ q)
    (hp : Root G (univ.erase p) u) (hq : Root G (univ.erase q) u) :
    Root G univ u := by
  refine ⟨mem_univ _, hp.2.1, fun v _ hne => ?_⟩
  by_cases hv : v = p
  · exact hq.2.2 v (mem_erase.mpr ⟨hv.symm ▸ hpq,mem_univ _⟩) hne
  · exact hp.2.2 v (mem_erase.mpr ⟨hv,mem_univ _⟩) hne

theorem clashRoot {G : Graph n} {p q u v : Fin n} (huv : u ≠ v)
    (hp : Root G (univ.erase p) u) (hq : Root G (univ.erase q) v) :
    v = p ∨ u = q := by
  by_cases a : v = p
  · exact Or.inl a
  by_cases b : u = q
  · exact Or.inr b
  have ha := (hp.2.2 v (mem_erase.mpr ⟨a,mem_univ _⟩) huv.symm).1
  have hb := (hq.2.2 u (mem_erase.mpr ⟨b,mem_univ _⟩) huv).2
  simp [ha] at hb

theorem root_from_four {G : Graph n} (p u : Fin 4 → Fin n)
    (hp : Function.Injective p) (h : ∀ i, Root G (univ.erase (p i)) (u i)) :
    ∃ a, Root G univ a := by
  by_contra hn
  push Not at hn
  have hu : Function.Injective u := by
    intro i j e
    by_contra hij
    apply hn (u i)
    exact glueRoot (hp.ne hij) (h i) (e ▸ h j)
  have c01 := clashRoot (hu.ne (by decide : (0 : Fin 4) ≠ 1)) (h 0) (h 1)
  have c02 := clashRoot (hu.ne (by decide : (0 : Fin 4) ≠ 2)) (h 0) (h 2)
  have c03 := clashRoot (hu.ne (by decide : (0 : Fin 4) ≠ 3)) (h 0) (h 3)
  have u12 := hu.ne (by decide : (1 : Fin 4) ≠ 2)
  have u13 := hu.ne (by decide : (1 : Fin 4) ≠ 3)
  have u23 := hu.ne (by decide : (2 : Fin 4) ≠ 3)
  have p12 := hp.ne (by decide : (1 : Fin 4) ≠ 2)
  have p13 := hp.ne (by decide : (1 : Fin 4) ≠ 3)
  have p23 := hp.ne (by decide : (2 : Fin 4) ≠ 3)
  grind

theorem deck_has_root_cards {G H : Graph (n+1)} (ds : SameDeck G H)
    {u : Fin (n+1)} (gu : Root G univ u) :
    ∃ p : Fin n → Fin (n+1), Function.Injective p ∧
      ∀ i, ∃ v, Root H (univ.erase (p i)) v := by
  obtain ⟨π,hπ⟩ := ds
  refine ⟨fun i => π (u.succAbove i), π.injective.comp (Fin.strictMono_succAbove u).injective,
    fun i => ?_⟩
  let q := u.succAbove i
  have hu : u ∈ (univ.erase q : Finset _) :=
    mem_erase.mpr ⟨(Fin.succAbove_ne u i).symm,mem_univ _⟩
  obtain ⟨σ,hσ⟩ := hπ q
  let e := cardIso σ hσ
  exact ⟨_, transferRoot e (root_restrict gu (erase_subset q univ) hu)⟩

/-- Any Boolean digraph on at least five vertices with an out-dominating source
is determined up to isomorphism by its vertex-deleted deck. -/
theorem reconstruct_universal_source {G H : Graph (n+1)} (hn : 4 ≤ n)
    (ds : SameDeck G H) {u : Fin (n+1)} (gu : Root G univ u) : Iso G H := by
  classical
  obtain ⟨p,hp,h⟩ := deck_has_root_cards ds gu
  choose w hw using h
  let f : Fin 4 → Fin n := Fin.castLE hn
  have hf : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)
  obtain ⟨v,hv⟩ := root_from_four (p ∘ f) (w ∘ f) (hp.comp hf) (fun i => hw (f i))
  exact reconstruct_of_roots ds gu hv

#print axioms reconstruct_universal_source


def TriangleFree (G : Graph n) :=
  ∀ a b c, G a b = true → G b c = true → G c a = true → False

theorem root_from_three {G : Graph n} (p u : Fin 3 → Fin n)
    (hp : Function.Injective p) (h : ∀ i, Root G (univ.erase (p i)) (u i))
    (ht : TriangleFree G) : ∃ a, Root G univ a := by
  by_contra hn
  push Not at hn
  have hu : Function.Injective u := by
    intro i j e
    by_contra hij
    apply hn (u i)
    exact glueRoot (hp.ne hij) (h i) (e ▸ h j)
  have u01 := hu.ne (by decide : (0 : Fin 3) ≠ 1)
  have u02 := hu.ne (by decide : (0 : Fin 3) ≠ 2)
  have u12 := hu.ne (by decide : (1 : Fin 3) ≠ 2)
  have p01 := hp.ne (by decide : (0 : Fin 3) ≠ 1)
  have p02 := hp.ne (by decide : (0 : Fin 3) ≠ 2)
  have p12 := hp.ne (by decide : (1 : Fin 3) ≠ 2)
  have c01 := clashRoot u01 (h 0) (h 1)
  have c02 := clashRoot u02 (h 0) (h 2)
  have c12 := clashRoot u12 (h 1) (h 2)
  have edge (i j : Fin 3) (hij : i ≠ j) (hj : u j ≠ p i) : G (u i) (u j) = true :=
    ((h i).2.2 _ (mem_erase.mpr ⟨hj,mem_univ _⟩) (hu.ne hij.symm)).1
  rcases c01 with a | a
  · have b : u 0 = p 2 := by grind
    have c : u 2 = p 1 := by grind
    refine ht (u 0) (u 2) (u 1) (edge 0 2 (by decide) ?_)
      (edge 2 1 (by decide) ?_) (edge 1 0 (by decide) ?_) <;> grind
  · have b : u 2 = p 0 := by grind
    have c : u 1 = p 2 := by grind
    refine ht (u 0) (u 1) (u 2) (edge 0 1 (by decide) ?_)
      (edge 1 2 (by decide) ?_) (edge 2 0 (by decide) ?_) <;> grind

theorem triangleFree_of_forward_deck {G H : Graph (n+1)} (hn : 3 ≤ n)
    (ds : SameDeck G H) (gF : Forward G) : TriangleFree H := by
  intro a b c hab hbc hca
  let s : Finset (Fin (n+1)) := {a,b,c}
  have hs : s.card ≤ 3 := by
    calc
      s.card ≤ ({b,c} : Finset (Fin (n+1))).card + 1 := card_insert_le _ _
      _ ≤ (({c} : Finset (Fin (n+1))).card + 1) + 1 :=
        Nat.add_le_add_right (card_insert_le _ _) _
      _ = 3 := by simp
  have hs' : s.card < (univ : Finset (Fin (n+1))).card := by
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨q, _, hq⟩ := exists_mem_notMem_of_card_lt_card hs'
  have aq : a ∈ (univ.erase q : Finset _) := by simp; intro e; exact hq (e ▸ (by simp [s] : a ∈ s))
  have bq : b ∈ (univ.erase q : Finset _) := by simp; intro e; exact hq (e ▸ (by simp [s] : b ∈ s))
  have cq : c ∈ (univ.erase q : Finset _) := by simp; intro e; exact hq (e ▸ (by simp [s] : c ∈ s))
  obtain ⟨π,hπ⟩ := deck_symm_dag ds
  obtain ⟨σ,hσ⟩ := hπ q
  let e := cardIso σ hσ
  have forward (i j : (univ.erase q : Finset _)) (hij : H i j = true) :
      (e.val i : Fin (n+1)) < e.val j :=
    gF _ _ ((e.property i j).symm.trans hij)
  exact (lt_irrefl _) ((forward ⟨a,aq⟩ ⟨b,bq⟩ hab).trans
    ((forward ⟨b,bq⟩ ⟨c,cq⟩ hbc).trans (forward ⟨c,cq⟩ ⟨a,aq⟩ hca)))

/-- A DAG with an out-dominating source is reconstructible from order four onward,
even when its competitor is not assumed acyclic. -/
theorem reconstruct_universal_source_dag {G H : Graph (n+1)} (hn : 3 ≤ n)
    (ds : SameDeck G H) (gF : Forward G) {u : Fin (n+1)} (gu : Root G univ u) : Iso G H := by
  classical
  obtain ⟨p,hp,h⟩ := deck_has_root_cards ds gu
  choose w hw using h
  let f : Fin 3 → Fin n := Fin.castLE hn
  have hf : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)
  obtain ⟨v,hv⟩ := root_from_three (p ∘ f) (w ∘ f) (hp.comp hf) (fun i => hw (f i))
    (triangleFree_of_forward_deck hn ds gF)
  exact reconstruct_of_roots ds gu hv

#print axioms reconstruct_universal_source_dag


theorem root_rename {G : Graph n} (σ : Equiv.Perm (Fin n)) {u : Fin n}
    (r : Root G univ u) : Root (rename G σ) univ (σ.symm u) := by
  refine ⟨mem_univ _, ?_, fun v _ hv => ?_⟩
  · simpa only [rename, Equiv.apply_symm_apply] using r.2.1
  · have hne : σ v ≠ u := by
      intro e
      exact hv ((σ.symm_apply_eq).mpr e.symm).symm
    simpa only [rename, Equiv.apply_symm_apply] using r.2.2 (σ v) (mem_univ _) hne

theorem reconstruct_universal_source_wf {G H : Graph (n+1)} (hn : 3 ≤ n)
    (ds : SameDeck G H) (gF : WellFounded (fun i j => G i j = true))
    {u : Fin (n+1)} (gu : Root G univ u) : Iso G H := by
  obtain ⟨σ, hs⟩ := topological_numbering G gF
  have dt := deck_symm_dag (deck_rename_right σ (deck_symm_dag ds))
  obtain ⟨ρ,hρ⟩ := reconstruct_universal_source_dag hn dt hs (root_rename σ gu)
  refine ⟨σ.symm.trans ρ, fun i j => ?_⟩
  simpa only [rename, Equiv.apply_symm_apply, Equiv.trans_apply] using hρ (σ.symm i) (σ.symm j)

def transpose (G : Graph n) : Graph n := fun x y => G y x

theorem transpose_deck {G H : Graph (n+1)} (d : SameDeck G H) :
    SameDeck (transpose G) (transpose H) := by
  obtain ⟨π,hπ⟩ := d
  refine ⟨π,fun p => ?_⟩
  obtain ⟨σ,hσ⟩ := hπ p
  exact ⟨σ, fun i j => hσ j i⟩

theorem transpose_iso {G H : Graph n} (e : Iso (transpose G) (transpose H)) : Iso G H := by
  obtain ⟨σ,hσ⟩ := e
  exact ⟨σ,fun i j => hσ j i⟩

theorem reconstruct_universal_sink {G H : Graph (n+1)} (hn : 4 ≤ n)
    (ds : SameDeck G H) {u : Fin (n+1)} (gu : Root (transpose G) univ u) : Iso G H :=
  transpose_iso (reconstruct_universal_source hn (transpose_deck ds) gu)

theorem reconstruct_universal_sink_wf {G H : Graph (n+1)} (hn : 3 ≤ n)
    (ds : SameDeck G H) (gF : WellFounded (fun i j => G i j = true))
    {u : Fin (n+1)} (gu : Root (transpose G) univ u) : Iso G H := by
  obtain ⟨σ,hσ⟩ := topological_numbering G gF
  have hwt : WellFounded (fun i j => transpose G i j = true) :=
    (InvImage.wf (fun i => (σ.symm i).rev) wellFounded_lt).mono (fun i j h => by
      change (σ.symm i).rev < (σ.symm j).rev
      rw [Fin.rev_lt_rev]
      apply hσ
      simpa only [rename, Equiv.apply_symm_apply, transpose] using h)
  exact transpose_iso (reconstruct_universal_source_wf hn (transpose_deck ds) hwt gu)

theorem iso_has_root {G H : Graph n} (e : Iso G H) {u : Fin n} (r : Root G univ u) :
    ∃ v, Root H univ v := by
  obtain ⟨σ, hσ⟩ := e
  let z : Fin n ≃ (univ : Finset (Fin n)) :=
    ⟨fun v => ⟨v,mem_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  let f : FIso G univ H univ := ⟨(z.symm.trans σ).trans z, fun i j => hσ i j⟩
  exact ⟨_, transferRoot f r⟩

def forkOut : Graph 3 := fun i j => i == 0 && j != 0

def forkIn : Graph 3 := fun i j => i != 2 && j == 2

theorem dag_sharp_at_three :
    Forward forkOut ∧ Forward forkIn ∧ Root forkOut univ 0 ∧
    SameDeck forkOut forkIn ∧ ¬ Iso forkOut forkIn := by
  have r : Root forkOut univ 0 := by unfold Root; decide
  refine ⟨by unfold Forward; decide, by unfold Forward; decide, r, ?_, ?_⟩
  · refine ⟨Equiv.swap 0 2, fun p => ⟨Equiv.refl _, ?_⟩⟩
    revert p
    decide
  · intro e
    have h : ¬ ∃ v, Root forkIn univ v := by unfold Root; decide
    exact h (iso_has_root e r)

def triangle : Graph 4 := fun i j =>
  (i == 1 && j == 2) || (i == 2 && j == 3) || (i == 3 && j == 1)

def triangleOut : Graph 4 := fun i j => triangle i j || (i == 0 && j != 0)

def triangleIn : Graph 4 := fun i j => triangle i j || (i != 0 && j == 0)

theorem general_sharp_at_four :
    Root triangleOut univ 0 ∧ SameDeck triangleOut triangleIn ∧
    ¬ Iso triangleOut triangleIn := by
  have r : Root triangleOut univ 0 := by unfold Root; decide
  refine ⟨r, ?_, ?_⟩
  · refine ⟨Equiv.refl _, fun p => ?_⟩
    let cyc : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
    let σ (p : Fin 4) := if p = 0 then Equiv.refl _ else if p = 2 then cyc.symm else cyc
    refine ⟨σ p, ?_⟩
    change ∀ i j, DagPathSquare.card triangleOut p i j =
      DagPathSquare.card triangleIn p (σ p i) (σ p j)
    revert p
    decide
  · intro e
    have h : ¬ ∃ v, Root triangleIn univ v := by unfold Root; decide
    exact h (iso_has_root e r)

#print axioms reconstruct_universal_source_wf
#print axioms reconstruct_universal_sink_wf
#print axioms dag_sharp_at_three
#print axioms general_sharp_at_four

end DagUniversal
