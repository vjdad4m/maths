import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Lattice.Nat

/-! A cycle with pendant triangles at opposite points. -/
namespace CactusForcing
open Finset SimpleGraph
abbrev d (k : ℕ) := k+3
abbrev N (k : ℕ) := 2*k+6
abbrev I (k : ℕ) := Fin (N k)
abbrev V (k : ℕ) := I k ⊕ (Bool × Bool)
abbrev base (k : ℕ) := cycleGraph (N k)
def pole (k : ℕ) (e : Bool) : I k := if e then ⟨d k,by dsimp [d,N];omega⟩ else 0
abbrev P (k : ℕ) (e : Bool) : V k := .inl (pole k e)
abbrev Q (k : ℕ) (e b : Bool) : V k := .inr (e,b)
def adjacent {k : ℕ} : V k → V k → Prop
 | .inl i, .inl j => (base k).Adj i j
 | .inl i, .inr (e,_) => i = pole k e
 | .inr (e,_), .inl i => i = pole k e
 | .inr (e,b), .inr (f,c) => e=f ∧ b≠c

instance {k : ℕ} : DecidableRel (@adjacent k) := fun x y => by
  rcases x with i|⟨e,b⟩ <;> rcases y with j|⟨f,c⟩ <;> unfold adjacent <;> infer_instance
def G (k : ℕ) : SimpleGraph (V k) where
  Adj := adjacent
  symm := ⟨fun x y h => by rcases x with i|⟨e,b⟩ <;> rcases y with j|⟨f,c⟩ <;>
                             simp only [adjacent] at * <;> first | exact h.symm | grind⟩
  loopless := ⟨fun x => by rcases x with i|⟨e,b⟩ <;> simp [adjacent]⟩
instance {k : ℕ} : DecidableRel (G k).Adj := inferInstanceAs (DecidableRel (@adjacent k))

private theorem poles_ne (k : ℕ) : pole k false ≠ pole k true := by
  intro h; have := congrArg Fin.val h; simp [pole,d] at this
private theorem pole_inj (k : ℕ) : Function.Injective (pole k) := by
  intro e f h; cases e <;> cases f <;> simp_all [poles_ne,Ne.symm (poles_ne k)]
private theorem inl_ne_tip {k} (i : I k) (e b : Bool) : Sum.inl i ≠ Q k e b := by simp
private def inclusion (k) : base k →g G k := ⟨Sum.inl,id⟩
theorem connected (k : ℕ) : (G k).Connected := by
  have reach (x : V k) : (G k).Reachable (P k false) x := by
    rcases x with i|⟨e,b⟩
    · exact ((cycleGraph_connected (n:=2*k+5)).preconnected (pole k false) i).map (inclusion k)
    · exact (((cycleGraph_connected (n:=2*k+5)).preconnected (pole k false) (pole k e)).map (inclusion k)).trans
        (show (G k).Adj (P k e) (Q k e b) from rfl).reachable
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

private theorem tip_neighbor {k e b} {x : V k} : (G k).Adj (Q k e b) x ↔ x=P k e ∨ x=Q k e (!b) := by
  rcases x with i|⟨f,c⟩
  · simp [G,adjacent]
  · cases b <;> cases c <;> simp [G,adjacent,eq_comm]
private theorem core_neighbors (k : ℕ) (i : I k) :
    (G k).neighborFinset (.inl i) = ((base k).neighborFinset i).disjSum
       (univ.filter fun p : Bool × Bool => i = pole k p.1) := by
  ext x
  rw [mem_neighborFinset]
  rcases x with j|⟨f,c⟩ <;> simp [mem_neighborFinset,G,adjacent]

theorem even_degree (k : ℕ) (x : V k) : Even ((G k).degree x) := by
  rcases x with i|⟨e,b⟩
  · change Even ((G k).neighborFinset (.inl i)).card
    rw [core_neighbors,card_disjSum]
    change Even ((base k).degree i + _)
    rw [cycleGraph_degree_three_le]
    by_cases h : ∃ e, i=pole k e
    · obtain ⟨e,rfl⟩ := h
      have he : (univ.filter fun p : Bool × Bool => pole k e = pole k p.1) = {(e,false),(e,true)} := by
        ext ⟨f,c⟩; cases c <;> simp [(pole_inj k).eq_iff,eq_comm]
      rw [he]; simp; decide
    · have he : (univ.filter fun p : Bool × Bool => i=pole k p.1) = ∅ := by
        ext p; simp; exact fun h' => h ⟨_,h'⟩
      rw [he]; simp
  · have hn : (G k).neighborFinset (Q k e b) = {P k e,Q k e (!b)} := by
      ext z; simp only [mem_neighborFinset,mem_insert,mem_singleton,tip_neighbor]
    change Even ((G k).neighborFinset (Q k e b)).card
    rw [hn]; simp

/-- Literal absence of a 4-clique. -/
def K4Free {α : Type*} (H : SimpleGraph α) : Prop :=
  ∀ (v : Fin 4 → α), Function.Injective v → ¬∀ i j, i ≠ j → H.Adj (v i) (v j)

private theorem clique3_neighbors {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj] (v : Fin 4 → α) (hi : Function.Injective v)
    (hc : ∀ i j, i≠j → H.Adj (v i) (v j)) (i : Fin 4) : 3 ≤ H.degree (v i) := by
  let f (j : Fin 3) : H.neighborSet (v i) := ⟨v (i.succAbove j),hc i _ (Fin.ne_succAbove i j)⟩
  have hinj : Function.Injective f := fun _ _ h => Fin.succAbove_right_injective (hi (congrArg Subtype.val h))
  simpa only [Fintype.card_fin,card_neighborSet_eq_degree] using Fintype.card_le_of_injective f hinj

theorem k4free (k : ℕ) : K4Free (G k) := by
  intro v hi hc
  by_cases h : ∃ i e b, v i=Q k e b
  · obtain ⟨i,e,b,he⟩ := h
    have hd := clique3_neighbors (G k) v hi hc i
    have hn : (G k).neighborFinset (Q k e b) = {P k e,Q k e (!b)} := by
      ext z; simp only [mem_neighborFinset,mem_insert,mem_singleton,tip_neighbor]
    rw [he,degree,hn] at hd
    simp at hd
  · have hcore (i : Fin 4) : ∃ j : I k, v i=.inl j := by
      cases he : v i with
      | inl j => exact ⟨j,rfl⟩
      | inr p => exact False.elim (h ⟨i,p.1,p.2,he⟩)
    choose j hj using hcore
    have hinj : Function.Injective j := by
      intro a b hab; apply hi; rw [hj a,hj b,hab]
    have hc' (a b : Fin 4) (hne : a≠b) : (base k).Adj (j a) (j b) := by
      have := hc a b hne; rwa [hj a,hj b] at this
    have hd := clique3_neighbors (base k) j hinj hc' 0
    rw [cycleGraph_degree_three_le] at hd
    omega

def Stable {α : Type*} (H : SimpleGraph α) (X : Set α) : Prop :=
  ∀ a∈X, ∀ b, H.Adj a b → (∀ c, H.Adj a c → c≠b → c∈X) → b∈X

def Forces {α : Type*} (H : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ X : Set α, (S : Set α) ⊆ X → Stable H X → ∀ v, v∈X

def Total {α : Type*} (H : SimpleGraph α) (S : Finset α) : Prop :=
  Forces H S ∧ ∀ x∈S, ∃ y∈S, H.Adj x y

def Conn {α : Type*} (H : SimpleGraph α) (S : Finset α) : Prop :=
  Forces H S ∧ (H.induce (S : Set α)).Connected

private theorem twin_hit {k : ℕ} {S : Finset (V k)} (hf : Forces (G k) S) (e : Bool) :
    ∃ b, Q k e b ∈ S := by
  by_contra! h
  let X : Set (V k) := {v | ∀ b, v≠Q k e b}
  have hin : (S : Set (V k)) ⊆ X := by
    intro x hx b he; exact h b (he ▸ hx)
  have hst : Stable (G k) X := by
    intro a ha z haz hn b he
    subst z
    rcases tip_neighbor.mp haz.symm with hp|hp
    · have hw : (G k).Adj a (Q k e (!b)) := hp ▸ (show (G k).Adj (P k e) (Q k e (!b)) from rfl)
      have hd : Q k e (!b) ≠ Q k e b := by cases b <;> simp
      exact hn _ hw hd (!b) rfl
    · exact ha (!b) hp
  exact hf X hin hst (Q k e false) false rfl

private theorem core_spreads (k : ℕ) {X : Set (V k)} (hx : Stable (G k) X)
    (ht : ∀ e b, Q k e b∈X) {i j : I k} (hij : (base k).Adj i j)
    (hi : Sum.inl i∈X) (hj : Sum.inl j∈X) : ∀ z : I k, Sum.inl z∈X := by
  have good {a b : I k} (h : (base k).Adj a b) (ha : Sum.inl a∈X) (hb : Sum.inl b∈X) :
      ∀ c, (base k).Adj b c → Sum.inl c∈X := by
    intro c hc
    by_cases hca : c=a
    · exact hca ▸ ha
    apply hx (.inl b) hb (.inl c) hc
    rintro (z|⟨e,q⟩) hz hne
    · change (base k).Adj b z at hz
      have hzc : z≠c := fun he => hne (congrArg Sum.inl he)
      by_cases hza : z=a
      · exact hza ▸ ha
      have hsub : {a,c,z} ⊆ (base k).neighborFinset b := by
        intro x h'
        simp only [mem_insert,mem_singleton] at h'
        rcases h' with rfl|rfl|rfl <;> apply (mem_neighborFinset _ _ _).mpr <;> first | assumption | exact h.symm
      have hcard := card_le_card hsub
      change _ ≤ (base k).degree b at hcard
      rw [cycleGraph_degree_three_le] at hcard
      simp [Ne.symm hca, Ne.symm hza,Ne.symm hzc] at hcard
    · exact ht e q
  intro z
  obtain ⟨p⟩ := (cycleGraph_connected (n:=2*k+5)).preconnected j z
  have trace {a b : I k} (q : (base k).Walk a b) (ha : Sum.inl a∈X)
      (hn : ∀ c, (base k).Adj a c → Sum.inl c∈X) : Sum.inl b∈X := by
    induction q with
    | nil => exact ha
    | cons h q ih => exact ih (hn _ h) (good h ha (hn _ h))
  exact trace p hj (good hij hi hj)

def S5 (k : ℕ) : Finset (V k) := {P k false,P k true,Q k false false,Q k true false,.inl 1}

private theorem first_adj (k : ℕ) : (base k).Adj (pole k false) 1 := by
  apply cycleGraph_adj.mpr; right; simp [pole]

theorem total_five (k : ℕ) : Total (G k) (S5 k) ∧ (S5 k).card=5 := by
  have hm (e : Bool) : P k e∈S5 k := by cases e <;> simp [S5]
  have hq (e : Bool) : Q k e false∈S5 k := by cases e <;> simp [S5]
  have hw : Sum.inl (1 : I k)∈S5 k := by simp [S5]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro X hSX hX
    have ht (e b : Bool) : Q k e b∈X := by
      cases b
      · exact hSX (hq e)
      · apply hX (Q k e false) (hSX (hq e)) (Q k e true) ⟨rfl,Bool.false_ne_true⟩
        intro z hz hne
        rcases tip_neighbor.mp hz with he|he
        · exact he ▸ hSX (hm e)
        · exact False.elim (hne he)
    rintro (z|⟨e,b⟩)
    · exact core_spreads k hX ht (first_adj k) (hSX (hm false)) (hSX hw) z
    · exact ht e b
  · intro x hx
    simp only [S5,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,hq false,rfl⟩
    · exact ⟨_,hq true,rfl⟩
    · exact ⟨_,hm false,rfl⟩
    · exact ⟨_,hm true,rfl⟩
    · exact ⟨_,hm false,(first_adj k).symm⟩
  · have hn : pole k true ≠ 1 := by
      intro he; have hv := congrArg Fin.val he; simp [pole,d] at hv
    have h0 : pole k false ≠ 1 := Fin.zero_ne_one
    simp [S5,P,Q,poles_ne k,hn,h0]

def height {k : ℕ} : V k → ℕ
 | .inl i => 1 + min i.val (N k-i.val)
 | .inr (false,_) => 0
 | .inr (true,_) => d k+2

private theorem base_lip {k : ℕ} {a b : I k} (ha : (base k).Adj a b) :
    min a.val (N k-a.val) ≤ min b.val (N k-b.val)+1 := by
  have oneDir {i j : I k} (h : (i-j).val = 1) :
      min i.val (N k-i.val) ≤ min j.val (N k-j.val)+1 ∧
      min j.val (N k-j.val) ≤ min i.val (N k-i.val)+1 := by
    have hi := i.isLt
    have hj := j.isLt
    by_cases hji : j ≤ i
    · rw [Fin.sub_val_of_le hji] at h
      omega
    · have hlt : i < j := lt_of_not_ge hji
      rw [Fin.coe_sub_iff_lt.mpr hlt] at h
      omega
  rcases cycleGraph_adj'.mp ha with h|h
  · exact (oneDir h).1
  · exact (oneDir h).2

private theorem height_step {k} {x y : V k} (ha : (G k).Adj x y) : height x ≤ height y+1 := by
  rcases x with i|⟨e,b⟩ <;> rcases y with j|⟨f,c⟩
  · change 1 + min i.val (N k-i.val) ≤ 1 + min j.val (N k-j.val) + 1
    have hb := base_lip ha
    omega
  · change i=pole k f at ha
    subst i; cases f <;> simp [height,pole,N,d]; omega
  · change j=pole k e at ha
    subst j; cases e <;> simp [height,pole,N,d]; omega
  · change e=f ∧ b≠c at ha
    obtain ⟨rfl,_⟩ := ha; cases e <;> simp [height]

theorem connected_lower (k : ℕ) {S : Finset (V k)} (hf : Conn (G k) S) :
    d k+3 ≤ S.card := by
  obtain ⟨a,ha⟩ := twin_hit hf.1 false
  obtain ⟨b,hb⟩ := twin_hit hf.1 true
  let L : (S : Set (V k)) := ⟨Q k false a,ha⟩
  let R : (S : Set (V k)) := ⟨Q k true b,hb⟩
  obtain ⟨p,hp⟩ := hf.2.exists_isPath R L
  have hs {u v : (S : Set (V k))} (w : ((G k).induce (S : Set (V k))).Walk u v) :
      height u.val ≤ height v.val + w.length := by
    induction w with
    | nil => simp
    | @cons a b c h w ih =>
      have he : height a.val ≤ height b.val+1 := height_step (k:=k) (show (G k).Adj a.val b.val from h)
      simp only [Walk.length_cons]
      omega
  have hl := hp.length_lt
  have hl' : p.length < S.card := by simpa using hl
  have he := hs p
  change d k+2 ≤ 0+p.length at he
  omega

noncomputable def totalNumber (k : ℕ) :=
  sInf {n | ∃ S : Finset (V k), S.card=n ∧ Total (G k) S}
noncomputable def connectedNumber (k : ℕ) :=
  sInf {n | ∃ S : Finset (V k), S.card=n ∧ Conn (G k) S}

theorem total_upper (k : ℕ) : totalNumber k ≤ 5 :=
  Nat.sInf_le (s:={n | ∃ S : Finset (V k), S.card=n ∧ Total (G k) S})
    ⟨S5 k,(total_five k).2,(total_five k).1⟩

private theorem univ_conn (k : ℕ) : Conn (G k) univ := by
  constructor
  · intro X h _ v; exact h (mem_univ v)
  · have eq : ((univ : Finset (V k)) : Set (V k))=Set.univ := coe_univ
    rw [eq]
    exact (G k).induceUnivIso.connected_iff.mpr (connected k)

theorem connected_bound (k : ℕ) : d k+3 ≤ connectedNumber k := by
  obtain ⟨S,hS,hs⟩ := Nat.sInf_mem (s:={n | ∃ S : Finset (V k), S.card=n ∧ Conn (G k) S})
    ⟨_,univ,rfl,univ_conn k⟩
  exact (connected_lower k hs).trans (Nat.le_of_eq hS)

/-- The gap grows at least linearly despite a uniform five-seed total witness. -/
theorem gap (k : ℕ) : (G k).Connected ∧ (∀ v, Even ((G k).degree v)) ∧ K4Free (G k) ∧
    totalNumber k ≤ 5 ∧ k+6 ≤ connectedNumber k :=
  ⟨connected k,even_degree k,k4free k,total_upper k,connected_bound k⟩

theorem normalized_273_false (k : ℕ) : ¬ connectedNumber k ≤ totalNumber k := by
  have h := (gap k).2.2.2
  omega

#print axioms gap
#print axioms normalized_273_false
/-! Sharpness of both forcing bounds. -/
private def tri (k : ℕ) (e : Bool) : Finset (V k) := {P k e,Q k e false,Q k e true}

private theorem disjoint_tri (k : ℕ) : Disjoint (tri k false) (tri k true) := by
  simp [tri,P,Q,Ne.symm (poles_ne k)]

private theorem tri_two {k : ℕ} {S : Finset (V k)} (ht : Total (G k) S) (e : Bool) :
    2 ≤ (S ∩ tri k e).card := by
  obtain ⟨b,hb⟩ := twin_hit ht.1 e
  obtain ⟨y,hy,ha⟩ := ht.2 _ hb
  have hb' : Q k e b ∈ tri k e := by cases b <;> simp [tri]
  have hy' : y ∈ tri k e := by
    rcases tip_neighbor.mp ha with h|h
    · simp [h,tri]
    · cases b <;> simp [h,tri]
  have hd := card_le_card (show {Q k e b,y} ⊆ S ∩ tri k e by
    intro x h
    rcases mem_insert.mp h with rfl|hx
    · exact mem_inter.mpr ⟨hb,hb'⟩
    · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨hy,hy'⟩)
  simpa [ha.ne] using hd

private theorem close_to_pole {k : ℕ} {e : Bool} {i : I k} (h : (base k).Adj (pole k e) i) :
    ∀ f, i ≠ pole k f := by
  intro f hi
  subst i
  cases e <;> cases f
  · exact h.ne rfl
  · have hh := height_step (x:=P k true) (y:=P k false) (show (G k).Adj _ _ from h.symm)
    simp [height,pole,N,d] at hh
    omega
  · have hh := height_step (x:=P k true) (y:=P k false) (show (G k).Adj _ _ from h)
    simp [height,pole,N,d] at hh
    omega
  · exact h.ne rfl

private theorem outside_core_neighbor {k : ℕ} {e : Bool} {i : I k} (h : (base k).Adj (pole k e) i) :
    Sum.inl i ∉ tri k false ∪ tri k true := by
  simp [tri,P,Q,close_to_pole h false,close_to_pole h true]

private theorem tri_stable (k : ℕ) :
    Stable (G k) ((tri k false ∪ tri k true : Finset _) : Set _) := by
  intro a ha z haz hn
  change a∈tri k false ∪ tri k true at ha
  obtain ⟨e,he⟩ : ∃ e, a∈tri k e := by
    rcases mem_union.mp ha with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have includeTri (e : Bool) : tri k e ⊆ tri k false ∪ tri k true := by
    cases e
    · exact subset_union_left
    · exact subset_union_right
  have tips (e b : Bool) : Q k e b∈tri k false ∪ tri k true :=
    includeTri e (by cases b <;> simp [tri])
  have poles (e : Bool) : P k e∈tri k false ∪ tri k true := includeTri e (by simp [tri])
  simp only [tri,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · rcases z with i|⟨f,c⟩
    · change (base k).Adj (pole k e) i at haz
      have hsub : (base k).neighborFinset (pole k e) ⊆ {i} := by
        intro j hj
        have h := (mem_neighborFinset _ _ _).mp hj
        by_contra hn'
        have hne : Sum.inl j ≠ (Sum.inl i : V k) := by simpa using hn'
        exact outside_core_neighbor h (hn (.inl j) h hne)
      have hd := card_le_card hsub
      change (base k).degree (pole k e) ≤ _ at hd
      rw [cycleGraph_degree_three_le,card_singleton] at hd
      omega
    · exact tips f c
  · rcases tip_neighbor.mp haz with h|h
    · exact h ▸ poles e
    · exact h ▸ tips e true
  · rcases tip_neighbor.mp haz with h|h
    · exact h ▸ poles e
    · exact h ▸ tips e false

theorem total_exact (k : ℕ) : totalNumber k = 5 := by
  refine le_antisymm (total_upper k) ?_
  obtain ⟨S,hs,hS⟩ := Nat.sInf_mem (s:={n | ∃ S : Finset (V k), S.card=n ∧ Total (G k) S})
    ⟨_,S5 k,rfl,(total_five k).1⟩
  change S.card = totalNumber k at hs
  rw [← hs]
  by_contra! h
  let A := S ∩ tri k false
  let B := S ∩ tri k true
  have hd : Disjoint A B := (disjoint_tri k).mono inter_subset_right inter_subset_right
  have hun : A ∪ B ⊆ S := union_subset inter_subset_left inter_subset_left
  have h4 : 4 ≤ (A ∪ B).card := by
    rw [card_union_of_disjoint hd]
    exact Nat.add_le_add (tri_two hS false) (tri_two hS true)
  have heq : A ∪ B=S := eq_of_subset_of_card_le hun (by omega)
  have hin : (S : Set (V k)) ⊆ ((tri k false ∪ tri k true : Finset (V k)) : Set (V k)) := by
    intro x hx
    change x∈S at hx
    rw [← heq] at hx
    rcases mem_union.mp hx with ha|hb
    · exact mem_union_left _ (mem_inter.mp ha).2
    · exact mem_union_right _ (mem_inter.mp hb).2
  exact outside_core_neighbor (first_adj k) (hS.1 _ hin (tri_stable k) (.inl 1))

private def coreMap (k : ℕ) : Fin (d k+1) ↪ V k :=
  ⟨fun i => Sum.inl ⟨i.val,by have := i.isLt; dsimp [d,N] at *; omega⟩,
   fun _ _ he => Fin.ext (congrArg (fun z : I k => z.val) (Sum.inl.inj he))⟩
private def arc (k : ℕ) : Finset (V k) :=
  insert (Q k false false) (insert (Q k true false) (univ.map (coreMap k)))

private theorem mem_arc (k : ℕ) {i : I k} (hi : i.val ≤ d k) : Sum.inl i ∈ arc k := by
  apply mem_insert_of_mem; apply mem_insert_of_mem
  exact mem_map.mpr ⟨⟨i.val,by omega⟩,mem_univ _,rfl⟩

private theorem arc_five (k : ℕ) : S5 k ⊆ arc k := by
  have poles (e : Bool) : P k e∈arc k := mem_arc k (by cases e <;> simp [pole])
  intro x hx; simp only [S5,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact poles false
  · exact poles true
  · simp [arc]
  · simp [arc]
  · exact mem_arc k (by simp [d])

private theorem arc_connected (k : ℕ) : ((G k).induce (arc k : Set (V k))).Connected := by
  let H := (G k).induce (arc k : Set (V k))
  let r : (arc k : Set (V k)) := ⟨P k false, mem_arc k (by simp [pole])⟩
  have reach (n : ℕ) (hn : n≤d k) :
      ∃ (hn' : n < N k) (hx : Sum.inl (⟨n,hn'⟩ : I k) ∈ arc k),
        H.Reachable r ⟨.inl ⟨n,hn'⟩,hx⟩ := by
    have hn' : n<N k := by dsimp [N,d] at *; omega
    refine ⟨hn',mem_arc k hn,?_⟩
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      have hprev : n≤d k := by omega
      obtain hreach := ih hprev (by omega)
      apply hreach.trans
      apply Adj.reachable
      change (base k).Adj ⟨n,_⟩ ⟨n+1,_⟩
      apply cycleGraph_adj'.mpr; right
      rw [Fin.sub_val_of_le (by exact Nat.le_succ n)]
      simp
  have any (x : (arc k : Set (V k))) : H.Reachable r x := by
    obtain ⟨x,hx⟩ := x
    change x∈arc k at hx
    simp only [arc,mem_insert,mem_map,mem_univ,true_and] at hx
    rcases hx with rfl|rfl|⟨j,rfl⟩
    · apply Adj.reachable
      exact (show (G k).Adj (P k false) (Q k false false) from rfl)
    · obtain ⟨_,_,hp⟩ := reach (d k) (le_refl _)
      exact hp.trans (Adj.reachable (show H.Adj _ _ from (show (G k).Adj (P k true) (Q k true false) from rfl)))
    · obtain ⟨_,_,hp⟩ := reach j.val (by have := j.isLt; omega)
      exact hp
  have : Nonempty (arc k : Set (V k)) := ⟨r⟩
  exact ⟨fun a b => (any a).symm.trans (any b)⟩

theorem connected_exact (k : ℕ) : connectedNumber k = d k+3 := by
  apply le_antisymm _ (connected_bound k)
  apply Nat.sInf_le (s:={n | ∃ S : Finset (V k), S.card=n ∧ Conn (G k) S})
  refine ⟨arc k,?_,⟨?_,arc_connected k⟩⟩
  · have ht (e : Bool) : Q k e false ∉ univ.map (coreMap k) := by
      simp [coreMap,Q,Finset.mem_map]
    simp [arc,ht]
  · intro X hSX hX
    exact (total_five k).1.1 X (fun x hx => hSX (arc_five k hx)) hX

#print axioms total_exact
#print axioms connected_exact
end CactusForcing
