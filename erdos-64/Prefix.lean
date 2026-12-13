import Labelled
import Mathlib.Data.Finset.Max

/-!
# Sound refutations for the induced-prefix search in Erdős 64

A certificate starts at the single root. A split names an open vertex and
a fresh label. It must cover retirement of a possible second defect and
every compatible choice of parents for the new vertex. Renaming unseen
vertices justifies using one fresh label. The proof is independent of the
compiled search and its counters. Isomorphic branches may share a proof.
-/

namespace Erdos64.Prefix
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

/-- The root has degree two. Until a second defect is retired, every other
vertex has a provisional quota of three. -/
def quota (r : V) (b : Option V) (x : V) : ℕ :=
  if x = r ∨ b = some x then 2 else 3

def front (r : V) (s : Finset V) (G : V → V → Prop) (b : Option V) :=
  s.filter fun x => degree s G x < quota r b x

def two (r : V) (s : Finset V) (G : V → V → Prop) (b : Option V) :=
  s.filter fun x => degree s G x + 2 ≤ quota r b x

/-- Specify all and only the old neighbours of a new vertex. -/
def extend (G : V → V → Prop) (y : V) (P : Finset V) (u v : V) : Prop :=
  if u = y then v ∈ P else if v = y then u ∈ P else G u v

/-- A simple old path whose endpoints are both proposed parents. -/
def Blocked (s : Finset V) (G : V → V → Prop) (P : Finset V) : Prop :=
  ∃ k : ℕ, (k = 2 ∨ k = 6 ∨ k = 14) ∧ ∃ f : Fin (k+1) → V,
    Function.Injective f ∧ (∀ i, f i ∈ s) ∧ f 0 ∈ P ∧ f (Fin.last k) ∈ P ∧
    ∀ i : Fin k, G (f i.castSucc) (f i.succ)

/-- A full target extending the induced prefix. The true second defect d
can be unseen, seen but unretired, or already retired. -/
structure Fits (r : V) (s : Finset V) (G : V → V → Prop) (b : Option V)
    (E : V → V → Prop) (d : V) : Prop where
  root : r ∈ s
  distinct : d ≠ r
  retired : ∀ a, b = some a → a ∈ s ∧ a = d
  agree : ∀ x ∈ s, ∀ y ∈ s, G x y ↔ E x y
  irrefl : ∀ x, ¬ E x x
  symm : ∀ x y, E x y → E y x
  connected : ConnectedOn univ E
  degrees : ∀ x, degree univ E x = if x = r ∨ x = d then 2 else 3
  free : ¬ ShortCycle univ E

variable {r : V} {s : Finset V} {G : V → V → Prop} {b : Option V}
    {E : V → V → Prop} {d x y : V}

/-- Joining the two ends of a simple old path to the same new vertex
would give a forbidden cycle, even in the presence of chords. -/
theorem Fits.unblocked (h : Fits r s G b E d) (hy : y ∉ s)
    {P : Finset V} (hp : ∀ v ∈ P, E y v) : ¬ Blocked s G P := by
  rintro ⟨k,hk,f,hin,hmem,hl,hr,hpath⟩
  let z (i : Fin (k+2)) := if h : i.val < k+1 then f ⟨i.val,h⟩ else y
  have hz : Function.Injective z := by
    intro i j he
    unfold z at he
    split at he <;> split at he
    · exact Fin.ext (congrArg (@Fin.val (k+1)) (hin he))
    · exact (hy (he ▸ hmem _)).elim
    · exact (hy (he.symm ▸ hmem _)).elim
    · exact Fin.ext (by omega)
  apply h.free
  refine ⟨k+2,by omega,z,hz,fun i => ⟨mem_univ _,?_⟩⟩
  by_cases hi : i.val < k
  · let j : Fin k := ⟨i.val,hi⟩
    have e1 : z i = f j.castSucc := by simp [z,j,show i.val < k+1 by omega]
    have e2 : z (succC i) = f j.succ := by
      simp [z,j,succC,show i.val + 1 < k+2 by omega,show i.val + 1 < k+1 by omega]
    rw [e1,e2]
    exact (h.agree _ (hmem _) _ (hmem _)).mp (hpath j)
  by_cases he : i.val = k
  · have e1 : z i = f (Fin.last k) := by simp [z,he,Fin.last]
    have e2 : z (succC i) = y := by simp [z,succC,he]
    rw [e1,e2]
    exact h.symm _ _ (hp _ hr)
  · have he' : i.val = k+1 := by omega
    have e1 : z i = y := by simp [z,he']
    have e2 : z (succC i) = f 0 := by simp [z,succC,he']
    rw [e1,e2]
    exact hp _ hl

theorem Fits.degree_split (h : Fits r s G b E d) (hx : x ∈ s) :
    degree (univ \ s) E x + degree s G x = degree univ E x := by
  have he : s.filter (G x) = s.filter (E x) := by
    ext a
    simp only [mem_filter]
    exact and_congr_right fun ha => h.agree _ hx _ ha
  unfold degree
  rw [he]
  simp only [card_filter]
  exact sum_sdiff (subset_univ s)

/-- The only slot not accounted for by actual edges can belong to the
unretired second defect. -/
theorem Fits.slots (h : Fits r s G b E d) (x : V) :
    quota r b x = degree univ E x + (if x = d ∧ b = none then 1 else 0) := by
  rw [h.degrees]
  unfold quota
  cases hb : b with
  | none => by_cases he : x = d <;> simp [he,h.distinct]
  | some a =>
    have := (h.retired a hb).2
    subst a
    simp [eq_comm]

theorem Fits.degree_le (h : Fits r s G b E d) (x : V) : degree univ E x ≤ 3 := by
  rw [h.degrees]
  split <;> decide

theorem Fits.is_open (h : Fits r s G b E d) (hx : x ∈ s) (hy : y ∉ s) (he : E x y) :
    x ∈ front r s G b := by
  have hp : 0 < degree (univ \ s) E x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,he⟩⟩
  have := h.degree_split hx
  exact mem_filter.mpr ⟨hx,by rw [h.slots]; omega⟩

/-- Each unresolved edge from the prefix must consume a distinct slot at
an unseen vertex. Double counting gives the exact capacity test used
before branching, with one unit of slack if retirement is still possible. -/
theorem Fits.capacity (h : Fits r s G b E d) :
    #(front r s G b) + #(two r s G b) ≤
      3 * (Fintype.card V - #s) + (if b = none then 1 else 0) := by
  let t := (univ : Finset V) \ s
  have cut : ∑ x ∈ s, degree t E x = ∑ y ∈ t, degree s E y := by
    simp only [degree,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    exact if_congr ⟨h.symm _ _,h.symm _ _⟩ rfl rfl
  have bound : ∑ x ∈ s, degree t E x ≤ 3 * (Fintype.card V - #s) := by
    rw [cut]
    have e := sum_mono_nat (s := t) (f := degree s E) (g := fun _ => 3)
      (fun y _ => (card_le_card (filter_subset_filter (E y) (subset_univ s))).trans
        (h.degree_le y))
    rw [sum_const_nat (m := 3) (fun _ _ => rfl)] at e
    simpa only [t,card_sdiff (subset_univ s),card_univ,Nat.mul_comm] using e
  have slack : (∑ x ∈ s, if x = d ∧ b = none then 1 else 0) ≤
      (if b = none then 1 else 0) := by
    by_cases hb : b = none
    · simp [hb]
      split <;> omega
    · simp [hb]
  unfold front two
  rw [card_filter,card_filter,← sum_add_distrib]
  apply le_trans _ (Nat.add_le_add bound slack)
  rw [← sum_add_distrib]
  apply sum_mono_nat
  intro x hx
  have e : degree t E x + degree s G x = degree univ E x := h.degree_split hx
  rw [h.slots]
  split_ifs <;> omega

/-- No unseen vertex can be adjacent to two members of C if each
pair already has a forbidden path. All slots of C (except possibly
one retirement) then require distinct unseen vertices. -/
theorem Fits.incompatible (h : Fits r s G b E d) (C : Finset V)
    (openC : C ⊆ front r s G b)
    (pairs : ∀ x ∈ C, ∀ z ∈ C, x ≠ z → Blocked s G {x,z}) :
    #C + #(C.filter fun x => degree s G x + 2 ≤ quota r b x) ≤
      Fintype.card V - #s + (if b = none then 1 else 0) := by
  let t := (univ : Finset V) \ s
  have cut : ∑ x ∈ C, degree t E x = ∑ y ∈ t, degree C E y := by
    simp only [degree,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    exact if_congr ⟨h.symm _ _,h.symm _ _⟩ rfl rfl
  have bound : ∑ x ∈ C, degree t E x ≤ Fintype.card V - #s := by
    rw [cut]
    have one (y : V) (hy : y ∈ t) : degree C E y ≤ 1 := by
      apply card_le_one.mpr
      intro x hx z hz
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      obtain ⟨hz,ez⟩ := mem_filter.mp hz
      by_contra hne
      refine h.unblocked (mem_sdiff.mp hy).2 ?_ (pairs x hx z hz hne)
      intro a ha
      rcases mem_insert.mp ha with e | e
      · exact e.symm ▸ ex
      · exact (mem_singleton.mp e).symm ▸ ez
    have e := sum_mono_nat (s := t) (f := degree C E) (g := fun _ => 1) one
    rw [sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one] at e
    simpa only [t,card_sdiff (subset_univ s),card_univ] using e
  have slack : (∑ x ∈ C, if x = d ∧ b = none then 1 else 0) ≤
      (if b = none then 1 else 0) := by
    by_cases hb : b = none
    · simp [hb]
      split <;> omega
    · simp [hb]
  have ones : #C = ∑ _x ∈ C, (1 : ℕ) := by simp
  rw [card_filter,ones,← sum_add_distrib]
  apply le_trans _ (Nat.add_le_add bound slack)
  rw [← sum_add_distrib]
  apply sum_mono_nat
  intro x hx
  obtain ⟨hs,ho⟩ := mem_filter.mp (openC hx)
  have e : degree t E x + degree s G x = degree univ E x := h.degree_split hs
  rw [h.slots] at ho ⊢
  rw [← e] at ho ⊢
  generalize (if x = d ∧ b = none then 1 else 0 : ℕ) = j at ho ⊢
  split <;> omega

/-- Transport a full target through an isomorphism of the induced
prefixes. No restrictions are imposed on edges to unseen vertices. -/
theorem Fits.transport (h : Fits r s G b E d) {H : V → V → Prop} (e : V ≃ V)
    (er : e r = r) (eb : ∀ a, b = some a → e a = a) (es : ∀ a ∈ s, e a ∈ s)
    (eg : ∀ u ∈ s, ∀ v ∈ s, H u v ↔ G (e u) (e v)) :
    Fits r s H b (fun u v => E (e u) (e v)) (e.symm d) := by
  refine ⟨h.root,?_,?_,?_,fun a => h.irrefl _,fun _ _ => h.symm _ _,?_,?_,?_⟩
  · intro he
    have hr := congrArg e he
    rw [e.apply_symm_apply,er] at hr
    exact h.distinct hr
  · intro a ha
    obtain ⟨hm,he⟩ := h.retired a ha
    exact ⟨hm,e.injective (by rw [eb _ ha,e.apply_symm_apply,he])⟩
  · intro u hu v hv
    exact (eg u hu v hv).trans (h.agree _ (es u hu) _ (es v hv))
  · intro u hu hn
    have hu' : u.image e ⊂ univ := by
      refine ⟨subset_univ _,fun hh => hu.2 ?_⟩
      intro i _
      obtain ⟨j,hj,hji⟩ := mem_image.mp (hh (mem_univ (e i)))
      exact e.injective hji ▸ hj
    obtain ⟨a,ha,c,hc,hac⟩ := h.connected _ hu' (hn.image e)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,rfl⟩ := e.surjective c
    exact ⟨i,hi,j,mem_sdiff.mpr ⟨mem_univ _,fun hj =>
      (mem_sdiff.mp hc).2 (mem_image_of_mem e hj)⟩,hac⟩
  · intro a
    have hd : degree univ (fun u v => E (e u) (e v)) a = degree univ E (e a) := by
      refine card_bij (fun x _ => e x) ?_ (fun _ _ _ _ he => e.injective he) ?_
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      · intro x hx
        refine ⟨e.symm x,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply x⟩
        simpa using (mem_filter.mp hx).2
    have hr : e a = r ↔ a = r := by
      conv_lhs => rhs; rw [← er]
      exact e.injective.eq_iff
    rw [hd,h.degrees,hr,e.apply_eq_iff_eq_symm_apply]
  · rintro ⟨k,hk,f,hi,hf⟩
    exact h.free ⟨k,hk,e ∘ f,e.injective.comp hi,fun i => ⟨mem_univ _,(hf i).2⟩⟩

/-- In particular, arbitrary permutations of unseen vertices are safe. -/
theorem Fits.rename (h : Fits r s G b E d) (e : V ≃ V) (fix : ∀ a ∈ s, e a = a) :
    Fits r s G b (fun u v => E (e u) (e v)) (e.symm d) := by
  refine h.transport e (fix _ h.root) (fun a ha => fix _ (h.retired a ha).1) ?_ ?_
  · intro a ha
    rwa [fix a ha]
  · intro u hu v hv
    rw [fix u hu,fix v hv]

/-- Taking all older neighbours at once preserves every edge and nonedge. -/
theorem Fits.grow (h : Fits r s G b E d) (hx : x ∈ s) (hy : y ∉ s) (he : E x y) :
    ∃ P : Finset V, x ∈ P ∧ P ⊆ front r s G b ∧ #P ≤ 3 ∧ ¬ Blocked s G P ∧
      Fits r (insert y s) (extend G y P) b E d ∧ P = s.filter (E y) := by
  let P := s.filter (E y)
  have hp : ∀ v ∈ P, E y v := fun _ hv => (mem_filter.mp hv).2
  refine ⟨P,mem_filter.mpr ⟨hx,h.symm _ _ he⟩,?_,?_,h.unblocked hy hp,?_,rfl⟩
  · intro a ha
    exact h.is_open (mem_filter.mp ha).1 hy (h.symm _ _ (hp _ ha))
  · exact (card_le_card (filter_subset_filter (E y) (subset_univ s))).trans (h.degree_le _)
  · refine ⟨mem_insert_of_mem h.root,h.distinct,?_,?_,h.irrefl,h.symm,h.connected,
      h.degrees,h.free⟩
    · intro a ha
      obtain ⟨hm,hd⟩ := h.retired a ha
      exact ⟨mem_insert_of_mem hm,hd⟩
    · intro a ha₀ c hc₀
      rcases mem_insert.mp ha₀ with rfl | ha <;> rcases mem_insert.mp hc₀ with rfl | hc
      · simp [extend,P,h.irrefl]
      · simp [extend,P,hc]
      · have hne : a ≠ c := fun e => hy (e ▸ ha)
        simp only [extend,hne,if_false,if_true,P,mem_filter,ha,true_and]
        exact ⟨h.symm _ _,h.symm _ _⟩
      · have hne : a ≠ y := fun e => hy (e ▸ ha)
        have hne' : c ≠ y := fun e => hy (e ▸ hc)
        simpa only [extend,hne,hne',if_false] using h.agree _ ha _ hc

/-- Select an unseen neighbour maximizing the prescribed score on its
old parents. All proposed parents satisfy any inherited bound. -/
theorem Fits.ordered_cover (h : Fits r s G b E d) (hx : x ∈ front r s G b)
    (fresh : s ≠ univ → y ∉ s) (score : Finset V → ℕ)
    (allowed : Finset V → Prop) (adm : ∀ w ∉ s, E x w → allowed (s.filter (E w))) :
    (b = none ∧ x ≠ r ∧ degree s G x = 2 ∧ Fits r s G (some x) E d) ∨
    (y ∉ s ∧ ∃ (P : Finset V) (F : V → V → Prop) (c : V),
      x ∈ P ∧ P ⊆ front r s G b ∧ #P ≤ 3 ∧ ¬ Blocked s G P ∧
      Fits r (insert y s) (extend G y P) b F c ∧ allowed P ∧
      ∀ v ∉ insert y s, F x v → score (s.filter (F v)) ≤ score P) := by
  obtain ⟨hm,ho⟩ := mem_filter.mp hx
  by_cases hz : degree (univ \ s) E x = 0
  · left
    have he := h.degree_split hm
    rw [h.slots] at ho
    have hr : x = d ∧ b = none := by
      by_contra hh
      rw [if_neg hh] at ho
      omega
    obtain ⟨rfl,hb⟩ := hr
    rw [h.degrees,if_pos (Or.inr rfl)] at he
    refine ⟨hb,h.distinct,by omega,h.root,h.distinct,?_,h.agree,h.irrefl,
      h.symm,h.connected,h.degrees,h.free⟩
    intro a ha
    have : x = a := Option.some.inj ha
    exact ⟨this ▸ hm,this.symm⟩
  right
  obtain ⟨w,hw,hmax⟩ := exists_max_image _ (fun v => score (s.filter (E v))) <|
    card_pos.mp (show 0 < degree (univ \ s) E x from Nat.pos_of_ne_zero hz)
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  have hn := (mem_sdiff.mp hw).2
  have hy := fresh (fun heq => hn (heq.symm ▸ mem_univ w))
  let e := Equiv.swap y w
  have fix (a : V) (ha : a ∈ s) : e a = a :=
    Equiv.swap_apply_of_ne_of_ne (fun he => hy (he ▸ ha)) (fun he => hn (he ▸ ha))
  have he' : E (e x) (e y) := by
    rw [fix _ hm,show e y = w from Equiv.swap_apply_left _ _]
    exact he
  obtain ⟨P,hx,hp,hl,hblock,hfit,hP⟩ := (h.rename e fix).grow hm hy he'
  have parents (v : V) : (s.filter fun u => E (e v) (e u)) = s.filter (E (e v)) := by
    ext u
    simp only [mem_filter]
    exact and_congr_right fun hu => by rw [fix u hu]
  have hpar : P = s.filter (E w) := by
    rw [hP,parents,show e y = w from Equiv.swap_apply_left _ _]
  refine ⟨hy,P,_,_,hx,hp,hl,hblock,hfit,by rw [hpar]; exact adm w hn he,?_⟩
  intro v hv hvx
  have hevs : e v ∉ s := by
    intro hvs
    have eq := e.injective (fix _ hvs)
    exact hv (mem_insert_of_mem (eq ▸ hvs))
  change E (e x) (e v) at hvx
  rw [fix _ hm] at hvx
  rw [hpar,parents]
  exact hmax _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hevs⟩,hvx⟩)

/-- For any chosen open vertex and any prescribed next label, either the
retirement branch or a legal parent set still admits a completion. -/
theorem Fits.cover (h : Fits r s G b E d) (hx : x ∈ front r s G b)
    (fresh : s ≠ univ → y ∉ s) :
    (b = none ∧ x ≠ r ∧ degree s G x = 2 ∧ Fits r s G (some x) E d) ∨
    (y ∉ s ∧ ∃ (P : Finset V) (F : V → V → Prop) (c : V),
      x ∈ P ∧ P ⊆ front r s G b ∧ #P ≤ 3 ∧ ¬ Blocked s G P ∧
      Fits r (insert y s) (extend G y P) b F c) := by
  rcases h.ordered_cover hx fresh (fun _ => 0) (fun _ => True) (fun _ _ _ => trivial) with
    hr | ⟨hy,P,F,c,hx,hp,hl,hb,hg,_⟩
  · exact Or.inl hr
  · exact Or.inr ⟨hy,P,F,c,hx,hp,hl,hb,hg⟩

/-- The two consecutive children of x may be considered together, in
decreasing order of any score on their neighbours in the original prefix.
The second child may also be adjacent to the first. -/
theorem Fits.pair {z : V} (h : Fits r s G b E d) (hx : x ∈ two r s G b)
    (fresh : s ≠ univ → y ∉ s) (next : insert y s ≠ univ → z ∉ insert y s)
    (score : Finset V → ℕ) :
    y ∉ s ∧ ∃ P : Finset V, x ∈ P ∧ P ⊆ front r s G b ∧ #P ≤ 3 ∧ ¬ Blocked s G P ∧
      let t := insert y s
      let H := extend G y P
      (b = none ∧ x ≠ r ∧ degree t H x = 2 ∧ ∃ F c, Fits r t H (some x) F c) ∨
      (z ∉ t ∧ ∃ Q : Finset V, x ∈ Q ∧ Q ⊆ front r t H b ∧ #Q ≤ 3 ∧ ¬ Blocked t H Q ∧
        score (Q.erase y) ≤ score P ∧ ∃ F c, Fits r (insert z t) (extend H z Q) b F c) := by
  obtain ⟨hm,hd⟩ := mem_filter.mp hx
  have hx' : x ∈ front r s G b := mem_filter.mpr ⟨hm,by omega⟩
  rcases h.ordered_cover hx' fresh score (fun _ => True) (fun _ _ _ => trivial) with
    hr | ⟨hy,P,F,c,hxp,hp,hl,hb,hg,_,hmax⟩
  · have hq : quota r b x ≤ 3 := by unfold quota; split <;> decide
    have := hr.2.2.1
    omega
  refine ⟨hy,P,hxp,hp,hl,hb,?_⟩
  let t := insert y s
  let H := extend G y P
  have plus : degree t H x = degree s G x + 1 := by
    have ne : x ≠ y := fun e => hy (e ▸ hm)
    have old : t.filter (H x) = insert y (s.filter (G x)) := by
      ext v
      by_cases hv : v = y
      · simp [hv,t,H,extend,ne,hxp]
      · simp [hv,t,H,extend,ne]
    unfold degree
    rw [old,card_insert_of_not_mem (fun h => hy (mem_filter.mp h).1)]
  have active : x ∈ front r t H b := mem_filter.mpr ⟨mem_insert_of_mem hm,by omega⟩
  have allowed (v : V) (hv : v ∉ t) (hvx : F x v) :
      score ((t.filter (F v)).erase y) ≤ score P := by
    have old : (t.filter (F v)).erase y = s.filter (F v) := by
      ext a
      by_cases he : a = y
      · simp [he,hy]
      · simp [t,he]
    rw [old]
    exact hmax _ hv hvx
  rcases hg.ordered_cover active next (fun _ => 0)
    (fun Q => score (Q.erase y) ≤ score P) allowed with
    ⟨hr,hne,hd,hr'⟩ | ⟨hz,Q,F',c',hxq,hq,hlq,hbq,hgq,hmq,_⟩
  · exact Or.inl ⟨hr,hne,hd,F,c,hr'⟩
  · exact Or.inr ⟨hz,Q,hxq,hq,hlq,hbq,hmq,F',c',hgq⟩

/-- A sealed prefix in a connected target must be the full graph and must
already have retired its second defect. -/
theorem Fits.sealed (h : Fits r s G b E d) (he : front r s G b = ∅) :
    s = univ ∧ b ≠ none := by
  have hf : s = univ := by
    by_contra hn
    have hu : s ⊂ univ := ⟨subset_univ s,fun hsub => hn (Subset.antisymm (subset_univ s) hsub)⟩
    obtain ⟨a,ha,v,hv,hev⟩ := h.connected s hu ⟨r,h.root⟩
    have hoop := h.is_open ha (mem_sdiff.mp hv).2 hev
    rw [he] at hoop
    simp at hoop
  refine ⟨hf,fun hb => ?_⟩
  have hm : d ∈ s := hf.symm ▸ mem_univ d
  have hsum := h.degree_split hm
  have ho : d ∈ front r s G b := by
    refine mem_filter.mpr ⟨hm,?_⟩
    rw [h.slots,if_pos ⟨rfl,hb⟩]
    omega
  rw [he] at ho
  simp at ho

/-- A refutation tree for induced-prefix branching. At full size
only retirement can still be taken. No constructor may close a successful
terminal state just because its frontier is empty. -/
inductive Refuted (r : V) : Finset V → (V → V → Prop) → Option V → Prop
  | overload {s G b}
      (bad : 3 * (Fintype.card V - #s) + (if b = none then 1 else 0) <
        #(front r s G b) + #(two r s G b)) : Refuted r s G b
  | incompatible {s G b} (C : Finset V) (openC : C ⊆ front r s G b)
      (pairs : ∀ x ∈ C, ∀ z ∈ C, x ≠ z → Blocked s G {x,z})
      (bad : Fintype.card V - #s + (if b = none then 1 else 0) <
        #C + #(C.filter fun x => degree s G x + 2 ≤ quota r b x)) : Refuted r s G b
  | sealed {s G b} (empty : front r s G b = ∅) (unfinished : s ≠ univ ∨ b = none) :
      Refuted r s G b
  | split {s G b} (x y : V) (active : x ∈ front r s G b) (fresh : s ≠ univ → y ∉ s)
      (retire : b = none → x ≠ r → degree s G x = 2 → Refuted r s G (some x))
      (grow : y ∉ s → ∀ P, x ∈ P → P ⊆ front r s G b → #P ≤ 3 → ¬ Blocked s G P →
        Refuted r (insert y s) (extend G y P) b) : Refuted r s G b
  | siblings {s G b} (x y z : V) (active : x ∈ two r s G b)
      (fresh : s ≠ univ → y ∉ s) (next : insert y s ≠ univ → z ∉ insert y s)
      (score : Finset V → ℕ)
      (retire : y ∉ s → ∀ P, x ∈ P → P ⊆ front r s G b → #P ≤ 3 → ¬ Blocked s G P →
        b = none → x ≠ r → degree (insert y s) (extend G y P) x = 2 →
        Refuted r (insert y s) (extend G y P) (some x))
      (grow : y ∉ s → ∀ P, x ∈ P → P ⊆ front r s G b → #P ≤ 3 → ¬ Blocked s G P →
        z ∉ insert y s → ∀ Q, x ∈ Q → Q ⊆ front r (insert y s) (extend G y P) b →
        #Q ≤ 3 → ¬ Blocked (insert y s) (extend G y P) Q → score (Q.erase y) ≤ score P →
        Refuted r (insert z (insert y s)) (extend (extend G y P) z Q) b) : Refuted r s G b
  | transfer {s G b H} (e : V ≃ V)
      (root : e r = r) (retired : ∀ a, b = some a → e a = a) (inside : ∀ a ∈ s, e a ∈ s)
      (edges : ∀ u ∈ s, ∀ v ∈ s, H u v ↔ G (e u) (e v))
      (sub : Refuted r s H b) : Refuted r s G b

/-- A derivation rules out every completion, independently of how its
active vertices and fresh labels were chosen. -/
theorem Refuted.sound (t : Refuted r s G b) : ∀ E d, ¬ Fits r s G b E d := by
  induction t with
  | overload bad =>
    intro E d h
    exact Nat.not_lt_of_ge h.capacity bad
  | incompatible C openC pairs bad =>
    intro E d h
    exact Nat.not_lt_of_ge (h.incompatible C openC pairs) bad
  | sealed empty unfinished =>
    intro E d h
    have he := h.sealed empty
    exact unfinished.elim (fun hs => hs he.1) he.2
  | split x y active fresh _ _ ih₁ ih₂ =>
    intro E d h
    rcases h.cover active fresh with ⟨hb,hx,hd,hr⟩ | ⟨hy,P,F,c,hx,hp,hl,hb,hg⟩
    · exact ih₁ hb hx hd E d hr
    · exact ih₂ hy P hx hp hl hb F c hg
  | siblings x y z active fresh next score _ _ ih₁ ih₂ =>
    intro E d h
    obtain ⟨hy,P,hx,hp,hl,hb,branches⟩ := h.pair active fresh next score
    rcases branches with ⟨hr,hne,hd,F,c,hf⟩ | ⟨hz,Q,hxq,hq,hlq,hbq,hmq,F,c,hf⟩
    · exact ih₁ hy P hx hp hl hb hr hne hd F c hf
    · exact ih₂ hy P hx hp hl hb hz Q hxq hq hlq hbq hmq F c hf
  | transfer e hr hb hs hg _ ih =>
    intro E d h
    exact ih _ _ (h.transport e hr hb hs hg)

/-- The equal-neighbourhood rule for a pair of candidate parents.
Swapping two non-root, unretired old vertices with identical rows and
columns preserves the prefix. A refutation using one of them as a parent
can therefore close the branch using the other. -/
theorem Refuted.twins {a c : V} {P : Finset V} (ha : a ∈ s) (hc : c ∈ s) (hy : y ∉ s)
    (har : a ≠ r) (hcr : c ≠ r) (hab : b ≠ some a) (hcb : b ≠ some c)
    (rows : ∀ v ∈ s, G a v ↔ G c v) (cols : ∀ v ∈ s, G v a ↔ G v c)
    (sub : Refuted r (insert y s) (extend G y (P.image (Equiv.swap a c))) b) :
    Refuted r (insert y s) (extend G y P) b := by
  let e := Equiv.swap a c
  have ey : e y = y := Equiv.swap_apply_of_ne_of_ne
    (fun h => hy (h.symm ▸ ha)) (fun h => hy (h.symm ▸ hc))
  have es (v : V) (hv : v ∈ s) : e v ∈ s := by
    by_cases h : v = a
    · simpa [e,h] using hc
    by_cases h' : v = c
    · simpa [e,h'] using ha
    rwa [show e v = v from Equiv.swap_apply_of_ne_of_ne h h']
  have ep (v : V) : v ∈ P.image e ↔ e v ∈ P := by
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      simpa [e] using hw
    · intro hv
      exact mem_image.mpr ⟨e v,hv,by simp [e]⟩
  have adj (u : V) (hu : u ∈ s) (v : V) (hv : v ∈ s) : G u v ↔ G (e u) (e v) := by
    calc
      G u v ↔ G u (e v) := by
        by_cases h : v = a
        · simpa [e,h] using cols _ hu
        by_cases h' : v = c
        · simpa [e,h'] using (cols _ hu).symm
        rw [show e v = v from Equiv.swap_apply_of_ne_of_ne h h']
      _ ↔ G (e u) (e v) := by
        by_cases h : u = a
        · simpa only [h,e,Equiv.swap_apply_left] using rows _ (es _ hv)
        by_cases h' : u = c
        · simpa only [h',e,Equiv.swap_apply_right] using (rows _ (es _ hv)).symm
        rw [show e u = u from Equiv.swap_apply_of_ne_of_ne h h']
  refine Refuted.transfer e (Equiv.swap_apply_of_ne_of_ne har.symm hcr.symm) ?_ ?_ ?_ sub
  · intro v hv
    exact Equiv.swap_apply_of_ne_of_ne (fun he => hab (he ▸ hv)) (fun he => hcb (he ▸ hv))
  · intro v hv
    rcases mem_insert.mp hv with h | h
    · rw [h,ey]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (es _ h)
  · intro u hu v hv
    have eq (i : V) : e i = y ↔ i = y := by
      conv_lhs => rhs; rw [← ey]
      exact e.injective.eq_iff
    by_cases h : u = y
    · simp only [extend,h,ey,if_true]
      exact ep v
    by_cases h' : v = y
    · simp only [extend,eq,h,h',if_true,if_false]
      exact ep u
    simp only [extend,eq,h,h',if_false]
    exact adj u ((mem_insert.mp hu).resolve_left h) v ((mem_insert.mp hv).resolve_left h')

/-- Each order needs just a singleton root with no adjacency information.
All labels other than the root can be assigned as the search progresses. -/
def RootRefuted (n : ℕ) (hn : 4 ≤ n) : Prop :=
  let r : Fin n := ⟨0,by omega⟩
  Refuted r {r} (fun _ _ => False) none

def Certificates (N : ℕ) : Prop :=
  ∀ n : ℕ, ∀ hn : 4 ≤ n, n % 2 = 0 → n ≤ N → RootRefuted n hn

theorem certificates_labelled {N : ℕ} (h : Certificates N) : LabelledSearch N := by
  intro n hn he hu M
  let r : Fin n := ⟨0,by omega⟩
  let d : Fin n := ⟨1,by omega⟩
  dsimp only
  intro hi hs hc hd
  by_contra hf
  apply (h n hn he hu).sound (matrixEdge M) d
  refine ⟨mem_singleton_self _,by simp [d,r],by simp,?_,hi,hs,hc,?_,hf⟩
  · intro u hu v hv
    obtain rfl := mem_singleton.mp hu
    obtain rfl := mem_singleton.mp hv
    simp [hi]
  · intro x
    rw [hd]
    have e : x.val < 2 ↔ x = r ∨ x = d := by
      simp only [Fin.ext_iff,r,d]
      omega
    simp only [e,r]
    split <;> rfl

theorem certificates_bipartite_144 [Nonempty V] (proofs : Certificates 34)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 144 ≤ Fintype.card V :=
  labelled_bipartite_144 (certificates_labelled proofs) E hs hbi hd hfree

#print axioms Fits.unblocked
#print axioms Fits.capacity
#print axioms Fits.incompatible
#print axioms Fits.cover
#print axioms Fits.pair
#print axioms Fits.sealed
#print axioms Refuted.sound
#print axioms Refuted.twins
#print axioms certificates_labelled
#print axioms certificates_bipartite_144

end
end Erdos64.Prefix
