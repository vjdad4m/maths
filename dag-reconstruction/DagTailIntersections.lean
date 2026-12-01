import DagTwoTails
import Mathlib.Data.Finset.Powerset

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails

namespace DagTailIntersections

set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def exactCount (D : Finset α) (c : α → Finset β) (p : Finset β) : Nat :=
  (D.filter (fun x => c x = p)).card

def aboveCount (D : Finset α) (c : α → Finset β) (p : Finset β) : Nat :=
  (D.filter (fun x => p ⊆ c x)).card

theorem above_eq_sum (D : Finset α) (c : α → Finset β) (S p : Finset β)
    (hc : ∀ x ∈ D, c x ⊆ S) :
    aboveCount D c p =
      ∑ q ∈ (S.powerset.filter (fun q => p ⊆ q)), exactCount D c q := by
  classical
  let U := S.powerset.filter (fun q => p ⊆ q)
  have he (q : Finset β) : exactCount D c q =
      ∑ x ∈ D, if c x = q then (1:Nat) else 0 := by
    exact (sum_boole (c · = q) D).symm
  have hp : aboveCount D c p =
      ∑ x ∈ D, if p ⊆ c x then (1:Nat) else 0 := by
    exact (sum_boole (p ⊆ c ·) D).symm
  change _ = ∑ q ∈ U, _
  rw [hp]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have hm : c x ∈ U ↔ p ⊆ c x := by simp [U,hc x hx]
  simp [hm]

theorem exact_of_above (D : Finset α) (c d : α → Finset β) (S : Finset β)
    (hc : ∀ x ∈ D, c x ⊆ S) (hd : ∀ x ∈ D, d x ⊆ S)
    (h : ∀ p ⊆ S, aboveCount D c p = aboveCount D d p) :
    ∀ p, exactCount D c p = exactCount D d p := by
  classical
  have w (p : Finset β) (hp : p ⊆ S) (k : Nat) (hk : S.card-p.card = k) :
      exactCount D c p = exactCount D d p := by
    induction k using Nat.strong_induction_on generalizing p with
    | h k ih =>
      let U := S.powerset.filter (fun q => p ⊆ q)
      have hh := h p hp
      rw [above_eq_sum D c S p hc, above_eq_sum D d S p hd] at hh
      change ∑ q ∈ U, exactCount D c q = ∑ q ∈ U, exactCount D d q at hh
      have hpu : p ∈ U := by simp [U,hp]
      rw [← sum_erase_add _ _ hpu, ← sum_erase_add _ _ hpu] at hh
      have he : (∑ q ∈ U.erase p, exactCount D c q) =
          ∑ q ∈ U.erase p, exactCount D d q := by
        apply sum_congr rfl
        intro q hq
        have hn := mem_erase.mp hq
        have hu : q ⊆ S ∧ p ⊆ q := by simpa [U] using hn.2
        have hpq : p.card < q.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu.2,hn.1.symm⟩)
        have hqs : q.card ≤ S.card := card_le_card hu.1
        exact ih (S.card-q.card) (by omega) q hu.1 rfl
      omega
  intro p
  by_cases hp : p ⊆ S
  · exact w p hp _ rfl
  · have z (f : α → Finset β) (hf : ∀ x ∈ D, f x ⊆ S) : exactCount D f p = 0 := by
      unfold exactCount
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr (fun x hx =>
        let e := mem_filter.mp hx
        hp (e.2 ▸ hf x e.1))
    rw [z c hc,z d hd]

def predCode (G : Graph n) (S : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  S.filter (fun v => G v x = true)

def vertexColor (G : Graph n) (S : Finset (Fin n)) (x : Fin n) :
    Fin n ⊕ Finset (Fin n) :=
  if x ∈ S then .inl x else .inr (predCode G S x)

def rule {n : Nat} : (Fin n ⊕ Finset (Fin n)) → (Fin n ⊕ Finset (Fin n)) → Bool
  | .inl i, .inr p => decide (i ∈ p)
  | _, _ => false

theorem color_rule {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    {S : Finset (Fin n)} (hs : tails G = S) :
    ∀ i j, G i j = rule (vertexColor G S i) (vertexColor G S j) := by
  intro i j
  by_cases si : i ∈ S <;> by_cases sj : j ∈ S
  · have f := no_incoming_to_tail gt (hs.symm ▸ sj) i
    simp [vertexColor,si,sj,rule,f]
  · simp [vertexColor,si,sj,rule,predCode]
  · have f := no_incoming_to_tail gt (hs.symm ▸ sj) i
    simp [vertexColor,si,sj,rule,f]
  · have f : G i j = false := Bool.eq_false_iff.mpr (fun e => si (hs ▸ edge_tail gl e))
    simp [vertexColor,si,sj,rule,f]

theorem recover_from_intersections {G H : Graph n}
    (gl : Loopless G) (hl : Loopless H) (gt : NoTwoStep G) (ht : NoTwoStep H)
    {S : Finset (Fin n)} (gs : tails G = S) (hs : tails H = S)
    (counts : ∀ p ⊆ S, aboveCount (univ \ S) (predCode G S) p =
      aboveCount (univ \ S) (predCode H S) p) : Iso G H := by
  have es := exact_of_above (univ \ S) (predCode G S) (predCode H S) S
    (fun x _ => filter_subset _ _) (fun x _ => filter_subset _ _) counts
  apply iso_of_coloring (vertexColor G S) (vertexColor H S) rule
    (color_rule gl gt gs) (color_rule hl ht hs)
  intro k
  cases k with
  | inl a =>
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨hu,hc⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨hu,?_⟩
      by_cases h : x ∈ S
      · simpa only [vertexColor,if_pos h] using hc
      · simp [vertexColor,h] at hc
    · intro hx
      obtain ⟨hu,hc⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨hu,?_⟩
      by_cases h : x ∈ S
      · simpa only [vertexColor,if_pos h] using hc
      · simp [vertexColor,h] at hc
  | inr p =>
    have e (K : Graph n) :
      (univ.filter (fun x => vertexColor K S x = Sum.inr p)).card =
        exactCount (univ \ S) (predCode K S) p := by
      unfold exactCount
      congr 1
      ext x
      constructor
      · intro hx
        obtain ⟨hu,hc⟩ := mem_filter.mp hx
        by_cases h : x ∈ S
        · simp [vertexColor,h] at hc
        · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,h⟩,by simpa [vertexColor,h] using hc⟩
      · intro hx
        obtain ⟨hd,hc⟩ := mem_filter.mp hx
        obtain ⟨hu,hn⟩ := mem_sdiff.mp hd
        exact mem_filter.mpr ⟨hu,by simp [vertexColor,hn,hc]⟩
    rw [e,e,es]

theorem equal_index_cards {G H : Graph (n+1)} (π : Equiv.Perm (Fin (n+1)))
    (d : ∀ p, Iso (DagPathSquare.card G p) (DagPathSquare.card H (π p))) :
    ∀ p, Iso (DagPathSquare.card G p) (DagPathSquare.card (rename H π) p) := by
  intro p
  obtain ⟨ρ,hρ⟩ := d p
  let e := inducedPerm π p
  refine ⟨ρ.trans e.symm,fun i j => ?_⟩
  have he (k : Fin n) : π (p.succAbove (e.symm k)) = (π p).succAbove k := by
    rw [← inducedPerm_apply π p (e.symm k),
      show inducedPerm π p = e from rfl, Equiv.apply_symm_apply]
  simpa only [DagPathSquare.card,rename,Equiv.trans_apply,he] using hρ i j

theorem flip_card_iso {G H : Graph (n+1)} (p q : Fin (n+1))
    (d : Iso (DagPathSquare.card G p) (DagPathSquare.card H q)) :
    Iso (DagPathSquare.card (transpose G) p) (DagPathSquare.card (transpose H) q) := by
  obtain ⟨ρ,hρ⟩ := d
  exact ⟨ρ,fun i j => hρ j i⟩

theorem tails_align {G H : Graph (n+1)} (hn : 4 ≤ n)
    (cards : ∀ p, Iso (DagPathSquare.card G p) (DagPathSquare.card H p))
    (noG : ∀ v, outdeg G v ≠ 1) (noH : ∀ v, outdeg H v ≠ 1) :
    tails G = tails H := by
  have d : SameDeck G H := ⟨Equiv.refl _,cards⟩
  have hc : (sources (transpose G)).card = (sources (transpose H)).card :=
    reconstruct_indeg_profile hn (transpose_deck d) 0
  ext p
  have h := deck_matches_source (flip_card_iso p p (cards p)) noG noH hc
  change outdeg G p = 0 ↔ outdeg H p = 0 at h
  simp only [tail_mem,Nat.pos_iff_ne_zero,ne_eq,h]

theorem erased_outdeg {G : Graph n} (gt : NoTwoStep G)
    {p : Fin n} (hp : p ∈ tails G) (v : Fin n) :
    indeg (transpose G) (univ.erase p) v = outdeg G v := by
  unfold outdeg indeg
  congr 1
  ext w
  simp only [mem_filter,mem_erase,mem_univ,true_and,and_true]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    intro e
    subst w
    have nf := no_incoming_to_tail gt hp v
    exact Bool.false_ne_true (nf.symm.trans h.2)

theorem erased_out_profile {G : Graph n} (gt : NoTwoStep G)
    {p : Fin n} (hp : p ∈ tails G) (k : Nat) :
    profile (transpose G) (univ.erase p) k =
      (((univ : Finset (Fin n)).filter (fun v => outdeg G v = k)).erase p).card := by
  unfold profile
  congr 1
  ext v
  simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, erased_outdeg gt hp]

theorem equal_outdeg_aligned {G H : Graph (n+1)} (hn : 4 ≤ n)
    (cards : ∀ p, Iso (DagPathSquare.card G p) (DagPathSquare.card H p))
    (gt : NoTwoStep G) (ht : NoTwoStep H) {p : Fin (n+1)}
    (gp : p ∈ tails G) (hp : p ∈ tails H) :
    outdeg G p = outdeg H p := by
  let k := outdeg G p
  let A := (univ : Finset (Fin (n+1))).filter (fun v => outdeg G v = k)
  let B := (univ : Finset (Fin (n+1))).filter (fun v => outdeg H v = k)
  have ha : p ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have eq : A.card = B.card :=
    reconstruct_indeg_profile hn (transpose_deck (show SameDeck G H from ⟨Equiv.refl _,cards⟩)) k
  obtain ⟨σ,hσ⟩ := flip_card_iso p p (cards p)
  have he := profile_iso (cardIso σ hσ) k
  rw [erased_out_profile gt gp, erased_out_profile ht hp] at he
  change (A.erase p).card = (B.erase p).card at he
  have pb : p ∈ B := by
    by_contra hb
    rw [card_erase_of_mem ha, erase_eq_of_notMem hb] at he
    have hpos := card_pos.mpr ⟨p,ha⟩
    omega
  exact (mem_filter.mp pb).2.symm


theorem indeg_code_card {G : Graph n} (gl : Loopless G)
    {S : Finset (Fin n)} (hs : tails G = S) (v : Fin n) :
    indeg G univ v = (predCode G S v).card := by
  unfold indeg predCode
  congr 1
  ext w
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    exact ⟨hs ▸ edge_tail gl h.2,h.2⟩
  · intro h
    refine ⟨?_,h.2⟩
    intro e
    subst w
    exact Bool.false_ne_true ((gl v).symm.trans h.2)

theorem above_full_profile {G : Graph n} (gl : Loopless G) (gt : NoTwoStep G)
    {S : Finset (Fin n)} (hs : tails G = S) (hn : S.Nonempty) :
    aboveCount (univ \ S) (predCode G S) S = profile G univ S.card := by
  unfold aboveCount profile
  congr 1
  ext v
  have he : S ⊆ predCode G S v ↔ indeg G univ v = S.card := by
    have sub := filter_subset (fun w : Fin n => G w v = true) S
    constructor
    · intro h
      rw [indeg_code_card gl hs]
      exact congrArg Finset.card (Subset.antisymm sub h)
    · intro h
      rw [indeg_code_card gl hs] at h
      have ce : predCode G S v = S := eq_of_subset_of_card_le sub (le_of_eq h.symm)
      exact ce.ge
  constructor
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,he.mp (mem_filter.mp h).2⟩
  · intro h
    have hv := he.mpr (mem_filter.mp h).2
    have no : v ∉ S := by
      intro vs
      obtain ⟨w,hw⟩ := hn
      have e := (mem_filter.mp (hv hw)).2
      have f := no_incoming_to_tail gt (hs.symm ▸ vs) w
      exact Bool.false_ne_true (f.symm.trans e)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,no⟩,hv⟩

theorem mem_code_above {G : Graph n} {S p : Finset (Fin n)} (hp : p ⊆ S) (v : Fin n) :
    p ⊆ predCode G S v ↔ ∀ i ∈ p, G i v = true := by
  constructor
  · intro h i hi
    exact (mem_filter.mp (h hi)).2
  · intro h i hi
    exact mem_filter.mpr ⟨hp hi,h i hi⟩

theorem above_eq_on_tail_card {G : Graph n} (gt : NoTwoStep G)
    {S p : Finset (Fin n)} (gs : tails G = S)
    (hp : p ⊆ S) (pn : p.Nonempty) {a : Fin n} (ha : a ∈ S) :
    aboveCount (univ \ S) (predCode G S) p =
      ((univ.erase a).filter (fun v => p ⊆ predCode G S v)).card := by
  unfold aboveCount
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨hd,hgood⟩ := mem_filter.mp hv
    have ns := (mem_sdiff.mp hd).2
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => ns (h.symm ▸ ha),mem_univ _⟩,hgood⟩
  · intro hv
    obtain ⟨_,hg⟩ := mem_filter.mp hv
    have ns : v ∉ S := by
      intro h
      obtain ⟨w,hw⟩ := pn
      have e := (mem_code_above hp v).mp hg w hw
      have f := no_incoming_to_tail gt (gs.symm ▸ h) w
      exact Bool.false_ne_true (f.symm.trans e)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ns⟩,hg⟩

theorem proper_subset_intersections {G H : Graph (n+1)} (hn : 4 ≤ n)
    (cards : ∀ a, Iso (DagPathSquare.card G a) (DagPathSquare.card H a))
    (gt : NoTwoStep G) (ht : NoTwoStep H)
    {S p : Finset (Fin (n+1))} (gs : tails G = S) (hs : tails H = S)
    (sep : ∀ x ∈ S, ∀ y ∈ S, outdeg G x = outdeg G y → x = y)
    (sub : p ⊆ S) (pn : p.Nonempty) (ne : p ≠ S) :
    aboveCount (univ \ S) (predCode G S) p =
      aboveCount (univ \ S) (predCode H S) p := by
  obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card
    (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩))
  obtain ⟨σ,hσ⟩ := cards a
  let e := cardIso σ hσ
  let tr : FIso (transpose G) (univ.erase a) (transpose H) (univ.erase a) :=
    ⟨e.val,fun i j => e.property j i⟩
  have fixed (v : (univ.erase a : Finset (Fin (n+1)))) (hv : (v : Fin (n+1)) ∈ S) :
      (e.val v : Fin (n+1)) = v := by
    have eq := indeg_iso tr v
    rw [erased_outdeg gt (gs.symm ▸ ha),erased_outdeg ht (hs.symm ▸ ha)] at eq
    change outdeg G v = outdeg H (e.val v) at eq
    have hp : (e.val v : Fin (n+1)) ∈ S := hs ▸ tail_mem.mpr
      (eq ▸ tail_mem.mp (gs.symm ▸ hv))
    have same := equal_outdeg_aligned hn cards gt ht (gs.symm ▸ hp) (hs.symm ▸ hp)
    exact sep _ hp _ hv (same.trans eq.symm)
  rw [above_eq_on_tail_card gt gs sub pn ha,above_eq_on_tail_card ht hs sub pn ha]
  apply card_filter_iso e.val
  intro v
  rw [mem_code_above sub, mem_code_above sub]
  constructor <;> intro old i hi
  · let w : (univ.erase a : Finset (Fin (n+1))) :=
      ⟨i,mem_erase.mpr ⟨fun x => na (x ▸ hi),mem_univ _⟩⟩
    have z := e.property w v
    have fw := fixed w (sub hi)
    change (e.val w : Fin (n+1)) = i at fw
    rw [fw] at z
    exact z.symm.trans (old i hi)
  · let w : (univ.erase a : Finset (Fin (n+1))) :=
      ⟨i,mem_erase.mpr ⟨fun x => na (x ▸ hi),mem_univ _⟩⟩
    have z := e.property w v
    have fw := fixed w (sub hi)
    change (e.val w : Fin (n+1)) = i at fw
    rw [fw] at z
    exact z.trans (old i hi)

/-- A digraph with no directed two-step walk is reconstructible when all
positive outdegrees are distinct and none is one. -/
theorem reconstruct_distinct_tails {G H : Graph (n+1)} (hn : 4 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (noG : ∀ v, outdeg G v ≠ 1)
    (sep : ∀ x ∈ tails G, ∀ y ∈ tails G, outdeg G x = outdeg G y → x = y) :
    Iso G H := by
  obtain ⟨π,mate⟩ := d
  let K := rename H π
  have cards : ∀ a, Iso (DagPathSquare.card G a) (DagPathSquare.card K a) := equal_index_cards π mate
  have dd : SameDeck G K := ⟨Equiv.refl _,cards⟩
  have kl := loopless_deck (by omega) dd gl
  have kt := noTwoStep_deck (by omega) dd gt
  have noK : ∀ v, outdeg K v ≠ 1 := no_one_of_profile
    ((reconstruct_indeg_profile hn (transpose_deck dd) 1).symm.trans (profile_one_zero noG))
  let S := tails G
  have align : tails K = S := (tails_align hn cards noG noK).symm
  have iso : Iso G K := by
    apply recover_from_intersections gl kl gt kt (S := S) rfl align
    intro p hp
    by_cases non : p.Nonempty
    · by_cases eq : p = S
      · subst p
        rw [above_full_profile gl gt rfl non, above_full_profile kl kt align non,
          reconstruct_indeg_profile hn dd]
      · exact proper_subset_intersections hn cards gt kt rfl align sep hp non eq
    · have hp0 : p = ∅ := Finset.not_nonempty_iff_eq_empty.mp non
      simp [aboveCount,hp0]
  obtain ⟨σ,hσ⟩ := iso
  exact ⟨σ.trans π,fun i j => hσ i j⟩

theorem reconstruct_distinct_tails_sharp {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (noG : ∀ v, outdeg G v ≠ 1)
    (sep : ∀ x ∈ tails G, ∀ y ∈ tails G, outdeg G x = outdeg G y → x = y) :
    Iso G H := by
  by_cases h : n = 3
  · subst n
    exact reconstruct_noTwoStep_four d gl gt
  · exact reconstruct_distinct_tails (by omega) d gl gt noG sep

theorem reconstruct_distinct_heads_sharp {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (noG : ∀ v, outdeg (transpose G) v ≠ 1)
    (sep : ∀ x ∈ tails (transpose G), ∀ y ∈ tails (transpose G),
      outdeg (transpose G) x = outdeg (transpose G) y → x = y) :
    Iso G H :=
  transpose_iso (reconstruct_distinct_tails_sharp hn (transpose_deck d) gl
    (fun i j k e f => gt k j i f e) noG sep)

#print axioms reconstruct_distinct_tails
#print axioms reconstruct_distinct_tails_sharp
#print axioms reconstruct_distinct_heads_sharp


theorem above_singleton_outdeg {G : Graph n} (gt : NoTwoStep G)
    {S : Finset (Fin n)} (hs : tails G = S) {a : Fin n} (ha : a ∈ S) :
    aboveCount (univ \ S) (predCode G S) {a} = outdeg G a := by
  unfold aboveCount outdeg indeg
  congr 1
  ext v
  have he : ({a} : Finset (Fin n)) ⊆ predCode G S v ↔ G a v = true :=
    (mem_code_above (singleton_subset_iff.mpr ha) v).trans (by simp)
  constructor
  · intro hv
    obtain ⟨hd,hp⟩ := mem_filter.mp hv
    have ns := (mem_sdiff.mp hd).2
    exact mem_filter.mpr ⟨mem_univ _,fun e => ns (e.symm ▸ ha),he.mp hp⟩
  · intro hv
    have e : G a v = true := (mem_filter.mp hv).2.2
    have no : v ∉ S := by
      intro vs
      have f := no_incoming_to_tail gt (hs.symm ▸ vs) a
      exact Bool.false_ne_true (f.symm.trans e)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,no⟩,he.mpr e⟩

theorem deletion_intersections {G H : Graph (n+1)}
    (gt : NoTwoStep G) (ht : NoTwoStep H)
    {S : Finset (Fin (n+1))} {a : Fin (n+1)}
    (gs : tails G = S) (hs : tails H = S) (ha : a ∈ S)
    (pn : (S.erase a).Nonempty)
    (e : FIso G (univ.erase a) H (univ.erase a)) :
    aboveCount (univ \ S) (predCode G S) (S.erase a) =
      aboveCount (univ \ S) (predCode H S) (S.erase a) := by
  let tr : FIso (transpose G) (univ.erase a) (transpose H) (univ.erase a) :=
    ⟨e.val,fun i j => e.property j i⟩
  have degree (v : (univ.erase a : Finset (Fin (n+1)))) : outdeg G v = outdeg H (e.val v) := by
    have eq := indeg_iso tr v
    rwa [erased_outdeg gt (gs.symm ▸ ha),erased_outdeg ht (hs.symm ▸ ha)] at eq
  have bij (v : (univ.erase a : Finset (Fin (n+1)))) :
      (v : Fin (n+1)) ∈ S ↔ (e.val v : Fin (n+1)) ∈ S := by
    constructor
    · intro hv
      have hh := tail_mem.mp (gs.symm ▸ hv)
      exact hs ▸ tail_mem.mpr ((degree v) ▸ hh)
    · intro hv
      have hh := tail_mem.mp (hs.symm ▸ hv)
      exact gs ▸ tail_mem.mpr ((degree v).symm ▸ hh)
  have sub : S.erase a ⊆ S := erase_subset _ _
  rw [above_eq_on_tail_card gt gs sub pn ha,above_eq_on_tail_card ht hs sub pn ha]
  apply card_filter_iso e.val
  intro v
  rw [mem_code_above sub, mem_code_above sub]
  constructor <;> intro old i hi
  · have hs' := mem_erase.mp hi
    let x : (univ.erase a : Finset (Fin (n+1))) :=
      ⟨i,mem_erase.mpr ⟨hs'.1,mem_univ _⟩⟩
    let w := e.val.symm x
    have ex : e.val w = x := e.val.apply_symm_apply x
    have hw : (w : Fin (n+1)) ∈ S := (bij w).mpr (by rw [ex]; exact hs'.2)
    have hww : (w : Fin (n+1)) ∈ S.erase a := mem_erase.mpr ⟨(mem_erase.mp w.2).1,hw⟩
    have z := e.property w v
    rw [ex] at z
    exact z.symm.trans (old w hww)
  · have hs' := mem_erase.mp hi
    let x : (univ.erase a : Finset (Fin (n+1))) :=
      ⟨i,mem_erase.mpr ⟨hs'.1,mem_univ _⟩⟩
    have hh : (e.val x : Fin (n+1)) ∈ S.erase a :=
      mem_erase.mpr ⟨(mem_erase.mp (e.val x).2).1,(bij x).mp hs'.2⟩
    exact (e.property x v).trans (old _ hh)

/-- A digraph with no directed two-step walk and at most three emitters is
reconstructible if none of its emitters has outdegree one. The emitters'
positive outdegrees need not be distinct. -/
theorem reconstruct_at_most_three_tails {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (noG : ∀ v, outdeg G v ≠ 1) (few : (tails G).card ≤ 3) : Iso G H := by
  by_cases hn' : 4 ≤ n
  · obtain ⟨π,mate⟩ := d
    let K := rename H π
    have cards : ∀ a, Iso (DagPathSquare.card G a) (DagPathSquare.card K a) := equal_index_cards π mate
    have dd : SameDeck G K := ⟨Equiv.refl _,cards⟩
    have kl := loopless_deck (by omega) dd gl
    have kt := noTwoStep_deck (by omega) dd gt
    have noK : ∀ v, outdeg K v ≠ 1 := no_one_of_profile
      ((reconstruct_indeg_profile hn' (transpose_deck dd) 1).symm.trans (profile_one_zero noG))
    let S := tails G
    have align : tails K = S := (tails_align hn' cards noG noK).symm
    have iso : Iso G K := by
      apply recover_from_intersections gl kl gt kt (S := S) rfl align
      intro p hp
      by_cases non : p.Nonempty
      · by_cases eq : p = S
        · subst p
          rw [above_full_profile gl gt rfl non, above_full_profile kl kt align non,
            reconstruct_indeg_profile hn' dd]
        by_cases small : p.card = 1
        · obtain ⟨a,rfl⟩ := card_eq_one.mp small
          have ha : a ∈ S := hp (mem_singleton_self _)
          rw [above_singleton_outdeg gt rfl ha,above_singleton_outdeg kt align ha]
          exact equal_outdeg_aligned hn' cards gt kt ha (align.symm ▸ ha)
        · obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card
            (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hp,eq⟩))
          have hsub : p ⊆ S.erase a := fun x hx =>
            mem_erase.mpr ⟨fun e => na (e ▸ hx),hp hx⟩
          have eqp : p = S.erase a := by
            apply eq_of_subset_of_card_le hsub
            rw [card_erase_of_mem ha]
            have hp0 := card_pos.mpr non
            change S.card ≤ 3 at few
            omega
          subst p
          obtain ⟨σ,hσ⟩ := cards a
          exact deletion_intersections gt kt rfl align ha non (cardIso σ hσ)
      · have hp0 : p = ∅ := Finset.not_nonempty_iff_eq_empty.mp non
        simp [aboveCount,hp0]
    obtain ⟨σ,hσ⟩ := iso
    exact ⟨σ.trans π,fun i j => hσ i j⟩
  · have he : n = 3 := by omega
    subst n
    exact reconstruct_noTwoStep_four d gl gt

theorem reconstruct_at_most_three_heads {G H : Graph (n+1)} (hn : 3 ≤ n)
    (d : SameDeck G H) (gl : Loopless G) (gt : NoTwoStep G)
    (noG : ∀ v, outdeg (transpose G) v ≠ 1)
    (few : (tails (transpose G)).card ≤ 3) : Iso G H :=
  transpose_iso (reconstruct_at_most_three_tails hn (transpose_deck d) gl
    (fun i j k e f => gt k j i f e) noG few)

#print axioms reconstruct_at_most_three_tails
#print axioms reconstruct_at_most_three_heads

end DagTailIntersections
