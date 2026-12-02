import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel

/-! A path of length d=k+2 with two private leaves on either end. -/
namespace CherryForcing
open Finset SimpleGraph
abbrev d (k : ℕ) := k+2
abbrev I (k : ℕ) := Fin (d k+1)
abbrev V (k : ℕ) := I k ⊕ (Bool × Bool)
abbrev base (k : ℕ) := pathGraph (d k+1)
def pole (k : ℕ) (e : Bool) : I k := if e then Fin.last (d k) else 0
abbrev P (k : ℕ) (e : Bool) : V k := .inl (pole k e)
abbrev Q (k : ℕ) (e b : Bool) : V k := .inr (e,b)
def adjacent {k : ℕ} : V k → V k → Prop
 | .inl i, .inl j => (base k).Adj i j
 | .inl i, .inr (e,_) => i = pole k e
 | .inr (e,_), .inl i => i = pole k e
 | .inr _, .inr _ => False
instance {k : ℕ} : DecidableRel (base k).Adj := fun _ _ => decidable_of_iff _ (pathGraph_adj.symm)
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
private def inclusion (k) : base k →g G k := ⟨Sum.inl,id⟩
theorem connected (k : ℕ) : (G k).Connected := by
  have reach (x : V k) : (G k).Reachable (P k false) x := by
    rcases x with i|⟨e,b⟩
    · exact ((pathGraph_preconnected _) (pole k false) i).map (inclusion k)
    · exact (((pathGraph_preconnected _) (pole k false) (pole k e)).map (inclusion k)).trans
        (show (G k).Adj (P k e) (Q k e b) from rfl).reachable
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

private theorem tip_neighbor {k e b} {x : V k} : (G k).Adj (Q k e b) x ↔ x=P k e := by
  rcases x with i|⟨f,c⟩ <;> simp [G,adjacent]

private def rank {k : ℕ} : V k → ℕ
 | .inl i => i.val
 | .inr _ => d k+1

private theorem unique_lower {k : ℕ} {a b c : V k} (hb : (G k).Adj a b) (hc : (G k).Adj a c)
    (hl : rank b ≤ rank a) (hr : rank c ≤ rank a) : b=c := by
  rcases a with i|⟨e,v⟩
  · rcases b with j|⟨f,b⟩ <;> rcases c with l|⟨g,c⟩ <;>
      simp [rank,G,adjacent,pathGraph_adj] at *
    all_goals first | exact Fin.ext (by omega) | have := i.isLt; omega
  · exact (tip_neighbor.mp hb).trans (tip_neighbor.mp hc).symm

theorem acyclic (k : ℕ) : (G k).IsAcyclic := by
  apply isAcyclic_iff_free_cycleGraph.mpr
  intro m hm
  obtain ⟨n,rfl⟩ : ∃ n, m=n+3 := ⟨m-3,by omega⟩
  rintro ⟨f⟩
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin (n+3))) (fun j => rank (f j)) univ_nonempty
  let a := i-1
  let b := i+1
  have ha : (cycleGraph (n+3)).Adj i a := by
    apply cycleGraph_adj.mpr; left; dsimp [a]; abel
  have hb : (cycleGraph (n+3)).Adj i b := by
    apply cycleGraph_adj.mpr; right; dsimp [b]; abel
  have he := f.injective (unique_lower (f.toHom.map_adj ha) (f.toHom.map_adj hb)
    (hi a (mem_univ _)) (hi b (mem_univ _)))
  have hz : (2 : Fin (n+3)) ≠ 0 := by exact ne_of_beq_false rfl
  apply hz
  calc (2:Fin (n+3)) = b-a := by dsimp [a,b]; abel
       _ = 0 := by rw [he,sub_self]

theorem tree (k : ℕ) : (G k).IsTree := ⟨connected k,acyclic k⟩
theorem bipartite (k : ℕ) : (G k).IsBipartite := (tree k).isBipartite
theorem trianglefree (k : ℕ) : (G k).CliqueFree 3 := (acyclic k).cliqueFree (by decide)
theorem chordal (k : ℕ) (n : ℕ) : IsEmpty (cycleGraph (n+4) ↪g G k) := by
  constructor; intro f
  exact isAcyclic_iff_free_cycleGraph.mp (acyclic k) (n+4) (by omega) ⟨f.toCopy⟩

private def prev {k : ℕ} (i : I k) : I k := ⟨i.val-1,by have := i.isLt; omega⟩
private def next {k : ℕ} (i : I k) : I k := ⟨min (i.val+1) (d k),by omega⟩
private def inner (k : ℕ) (e : Bool) : I k := if e then ⟨d k-1,by omega⟩ else 1

private theorem pole_core {k : ℕ} {e : Bool} {i : I k} :
    (base k).Adj (pole k e) i ↔ i=inner k e := by
  rw [pathGraph_adj,Fin.ext_iff]
  have hi := i.isLt
  cases e <;> simp [inner,pole,d] at * <;> omega
private theorem inner_ne (k : ℕ) (e f : Bool) : inner k e ≠ pole k f := by
  intro h; have hv := congrArg Fin.val h
  cases e <;> cases f <;> simp [inner,pole,d] at hv

private theorem pole_neighbor {k : ℕ} {e : Bool} {z : V k} :
    (G k).Adj (P k e) z ↔ z=.inl (inner k e) ∨ z=Q k e false ∨ z=Q k e true := by
  rcases z with i|⟨f,b⟩
  · simpa only [Sum.inl.injEq,Sum.inl_ne_inr,or_false] using (show (G k).Adj (P k e) (.inl i) ↔ i=inner k e from pole_core)
  · cases b <;> simp [G,adjacent,(pole_inj k).eq_iff,eq_comm]

theorem subcubic (k : ℕ) (x : V k) : (G k).degree x ≤ 3 := by
  rcases x with i|⟨e,b⟩
  · by_cases h : ∃ e, i=pole k e
    · obtain ⟨e,rfl⟩ := h
      have sub : (G k).neighborFinset (P k e) ⊆ {Sum.inl (inner k e),Q k e false,Q k e true} := by
        intro z hz; exact (by simpa only [mem_insert,mem_singleton] using pole_neighbor.mp ((mem_neighborFinset _ _ _).mp hz))
      have hc := card_le_card sub
      simpa using hc
    · have hsub : (G k).neighborFinset (.inl i) ⊆ {Sum.inl (prev i),Sum.inl (next i)} := by
        rintro (j|⟨e,b⟩) hz
        · rcases pathGraph_adj.mp (((G k).mem_neighborFinset _ _).mp hz) with hj|hj
          · apply mem_insert_of_mem; apply mem_singleton.mpr; apply congrArg Sum.inl; apply Fin.ext
            have := j.isLt; change _=min _ _; omega
          · apply mem_insert.mpr; left; apply congrArg Sum.inl; apply Fin.ext; change _= _-1; omega
        · exact False.elim (h ⟨e,(mem_neighborFinset _ _ _).mp hz⟩)
      exact (card_le_card hsub).trans (by have := card_insert_le (Sum.inl (prev i) : V k) {Sum.inl (next i)}; simp at *; omega)
  · have hsub : (G k).neighborFinset (Q k e b) ⊆ {P k e} := by
      intro z hz; exact mem_singleton.mpr (tip_neighbor.mp ((mem_neighborFinset _ _ _).mp hz))
    exact (card_le_card hsub).trans (by simp)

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
    have hp := tip_neighbor.mp haz.symm
    have hw : (G k).Adj a (Q k e (!b)) := hp ▸ (show (G k).Adj (P k e) (Q k e (!b)) from rfl)
    have hd : Q k e (!b) ≠ Q k e b := by cases b <;> simp
    exact hn _ hw hd (!b) rfl

  exact hf X hin hst (Q k e false) false rfl

private theorem univ_conn (k : ℕ) : Conn (G k) univ := by
  constructor
  · intro X h _ v; exact h (mem_univ v)
  · have eq : ((univ : Finset (V k)) : Set (V k))=Set.univ := coe_univ
    rw [eq]
    exact (G k).induceUnivIso.connected_iff.mpr (connected k)

def spine (k : ℕ) := (univ : Finset (I k)).map (Function.Embedding.inl : I k ↪ V k)
private def arc (k : ℕ) : Finset (V k) := insert (Q k false false) (insert (Q k true false) (spine k))
private def four (k : ℕ) (b : Bool → Bool) : Finset (V k) :=
  {P k false,P k true,Q k false (b false),Q k true (b true)}
private def five (k : ℕ) := insert (Q k false true) (four k (fun _ => false))
private theorem four_card (k : ℕ) (b : Bool→Bool) : (four k b).card=4 := by
  simp [four,P,Q,poles_ne k]
private theorem four_pole (k : ℕ) (b : Bool→Bool) (e : Bool) : P k e∈four k b := by cases e <;> simp [four]
private theorem four_tip (k : ℕ) (b : Bool→Bool) (e : Bool) : Q k e (b e)∈four k b := by cases e <;> simp [four]
private theorem four_miss (k : ℕ) (b : Bool→Bool) (e : Bool) : Q k e (!(b e))∉four k b := by
  cases e <;> simp [four,Q,P]
private theorem four_inner (k : ℕ) (b : Bool→Bool) (e : Bool) : Sum.inl (inner k e)∉four k b := by
  simp [four,Q,P,inner_ne]

private theorem limited (k : ℕ) (b : Bool → Bool) : Stable (G k) (four k b : Set (V k)) := by
  intro a ha z haz hn
  change a∈four k b at ha
  have poles (e : Bool) (hz : (G k).Adj (P k e) z)
      (hm : ∀ c,(G k).Adj (P k e) c → c≠z → c∈four k b) : z∈four k b := by
    have hc : z=.inl (inner k e) := by
      by_contra he
      exact four_inner k b e (hm _ (pole_neighbor.mpr (Or.inl rfl)) (Ne.symm he))
    exact False.elim (four_miss k b e (hm _ rfl (hc ▸ (by simp))))
  simp only [four,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact poles false haz hn
  · exact poles true haz hn
  · exact (tip_neighbor.mp haz) ▸ four_pole k b false
  · exact (tip_neighbor.mp haz) ▸ four_pole k b true

private theorem seed_lower {k : ℕ} {S : Finset (V k)} (hf : Total (G k) S) : 5 ≤ S.card := by
  choose b hb using twin_hit hf.1
  have hp (e : Bool) : P k e∈S := by
    obtain ⟨y,hy,ha⟩ := hf.2 _ (hb e)
    exact (tip_neighbor.mp ha) ▸ hy
  have hsub : four k b ⊆ S := by
    intro x hx; simp only [four,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> first | apply hp | apply hb
  by_contra! h
  have he := eq_of_subset_of_card_le hsub (by rw [four_card]; omega)
  subst S
  exact four_miss k b false (hf.1 _ (fun _ hx => hx) (limited k b) _)

private theorem backbone {k : ℕ} {X : Set (V k)} (hx : Stable (G k) X)
    (hp : P k false∈X) (ht : ∀ b,Q k false b∈X) : ∀ i:I k, Sum.inl i∈X := by
  have atN (n : ℕ) (hn : n≤d k) : Sum.inl (⟨n,by omega⟩ : I k)∈X := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hp
      | succ n =>
        let a : I k := ⟨n,by omega⟩
        let z : I k := ⟨n+1,by omega⟩
        have hax : Sum.inl a∈X := ih n (by omega) (by omega)
        apply hx (.inl a) hax (.inl z) (show (base k).Adj a z from pathGraph_adj.mpr (Or.inl rfl))
        rintro (j|⟨e,b⟩) hj hne
        · rcases pathGraph_adj.mp (show (base k).Adj a j from hj) with he|he
          · exact False.elim (hne (congrArg Sum.inl (Fin.ext he.symm)))
          · have hv : j.val+1=n := he
            exact ih j.val (by omega) (by omega)
        · change a=pole k e at hj
          cases e
          · exact ht b
          · have hv := congrArg Fin.val hj
            simp [a,pole] at hv; omega
  intro i; exact atN i.val (by have := i.isLt; omega)

private theorem finish {k : ℕ} {X : Set (V k)} (hx : Stable (G k) X)
    (rails : ∀ i:I k, Sum.inl i∈X) (tips : ∀ e, Q k e false∈X) : ∀ v, v∈X := by
  rintro (i|⟨e,b⟩)
  · exact rails _
  · cases b
    · exact tips e
    · apply hx (P k e) (rails _) (Q k e true) rfl
      intro c hc hne
      rcases pole_neighbor.mp hc with he|he|he
      · exact he ▸ rails _
      · exact he ▸ tips e
      · exact False.elim (hne he)

theorem five_total (k : ℕ) : Total (G k) (five k) ∧ (five k).card=5 := by
  have hp (e : Bool) : P k e∈five k := mem_insert_of_mem (four_pole ..)
  have ht (e : Bool) : Q k e false∈five k := mem_insert_of_mem (four_tip k (fun _ => false) e)
  have hl : Q k false true∈five k := mem_insert_self ..
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro X hSX hX
    apply finish hX _ (fun e => hSX (ht e))
    exact backbone hX (hSX (hp false)) (fun b => by cases b <;> first | exact hSX (ht false) | exact hSX hl)
  · intro x hx
    simp only [five,four,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,hp false,rfl⟩
    · exact ⟨_,ht false,rfl⟩
    · exact ⟨_,ht true,rfl⟩
    · exact ⟨_,hp false,rfl⟩
    · exact ⟨_,hp true,rfl⟩
  · have hm : Q k false true ∉ four k (fun _ => false) := four_miss k _ false
    rw [five,card_insert_of_notMem hm,four_card]

def height {k : ℕ} : V k → ℕ
 | .inl i => i.val+1
 | .inr (false,_) => 0
 | .inr (true,_) => d k+2

private theorem height_step {k} {x y : V k} (ha : (G k).Adj x y) : height x ≤ height y+1 := by
  rcases x with i|⟨e,b⟩ <;> rcases y with j|⟨f,c⟩
  · rcases pathGraph_adj.mp (show (base k).Adj i j from ha) with h|h <;> simp [height] <;> omega
  · change i=pole k f at ha; subst i; cases f <;> simp [height,pole]
  · change j=pole k e at ha; subst j; cases e <;> simp [height,pole]
  · exact False.elim ha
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

theorem total_exact (k : ℕ) : totalNumber k = 5 := by
  let T := {n | ∃ S : Finset (V k), S.card=n ∧ Total (G k) S}
  have hw : 5∈T := ⟨_,(five_total k).2,(five_total k).1⟩
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨S,hS,hf⟩ := Nat.sInf_mem (s:=T) ⟨_,hw⟩
  exact (seed_lower hf).trans (Nat.le_of_eq hS)

private theorem rails_arc (k : ℕ) (i : I k) : Sum.inl i∈arc k := by simp [arc,spine]
private theorem tips_arc (k : ℕ) (e : Bool) : Q k e false∈arc k := by cases e <;> simp [arc]
private theorem arc_conn (k : ℕ) : Conn (G k) (arc k) := by
  refine ⟨fun X hSX hX => finish hX (fun i => hSX (rails_arc k i)) (fun e => hSX (tips_arc k e)),?_⟩
  let H := (G k).induce (arc k : Set (V k))
  let f : base k →g H := ⟨fun i => ⟨.inl i,rails_arc k i⟩,fun h => h⟩
  have reach (x : (arc k : Set (V k))) : H.Reachable (f 0) x := by
    obtain ⟨v,hv⟩ := x
    change v∈arc k at hv
    rcases v with i|⟨e,b⟩
    · exact ((pathGraph_preconnected _) 0 i).map f
    · apply (((pathGraph_preconnected _) 0 (pole k e)).map f).trans
      apply Adj.reachable
      exact (show (G k).Adj (P k e) (Q k e b) from rfl)
  have : Nonempty (arc k : Set (V k)) := ⟨f 0⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem connected_exact (k : ℕ) : connectedNumber k = d k+3 := by
  let T := {n | ∃ S : Finset (V k), S.card=n ∧ Conn (G k) S}
  have hw : d k+3∈T := ⟨arc k,by simp [arc,spine,I],arc_conn _⟩
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨S,hS,hf⟩ := Nat.sInf_mem (s:=T) ⟨_,hw⟩
  exact (connected_lower k hf).trans (Nat.le_of_eq hS)

/-- At spine length 12 the same connected tree refutes all four catalogue
rows, including the half-integral equivalent writing of the final bound. -/
theorem catalogue :
    Fintype.card (V 10)=17 ∧ (G 10).IsTree ∧ (G 10).IsBipartite ∧
    (∀ n, IsEmpty (cycleGraph (n+4) ↪g G 10)) ∧ (G 10).CliqueFree 3 ∧
    (∀ v, (G 10).degree v≤3) ∧ totalNumber 10=5 ∧ connectedNumber 10=15 ∧
    ¬((connectedNumber 10 : ℚ)≤4*(totalNumber 10 : ℚ)-6) ∧
    ¬((connectedNumber 10 : ℚ)≤2*(totalNumber 10 : ℚ)-2) ∧
    ¬((connectedNumber 10 : ℚ)≤2*(totalNumber 10 : ℚ)-3) ∧
    ¬((1/2:ℚ)*connectedNumber 10+3/2≤totalNumber 10) := by
  refine ⟨by simp [V,I,d],tree _,bipartite _,chordal _,trianglefree _,subcubic _,total_exact _,connected_exact _,?_⟩
  rw [connected_exact,total_exact]; norm_num [d]

#print axioms total_exact
#print axioms connected_exact
#print axioms catalogue
end CherryForcing
