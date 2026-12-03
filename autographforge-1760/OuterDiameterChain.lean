import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Prod

/-! A chain of squares with pendants refutes AutoGraphForge normalized row 1760. -/
namespace OuterDiameter
open Finset SimpleGraph
set_option maxHeartbeats 8000000
set_option linter.unnecessarySeqFocus false

abbrev Out (k : ℕ) := Fin (3*k)
abbrev Centers (k : ℕ) := Fin k × Bool
abbrev V (k : ℕ) := Out k ⊕ Centers k

def rowAdj {k : ℕ} (p q : Out k) : Prop :=
  p.val+1=q.val ∨ q.val+1=p.val
def attaches {k : ℕ} (p : Out k) (c : Centers k) : Prop :=
  p.val/3=c.1.val ∧ (p.val%3=1 ↔ c.2=true)

def Adj {k : ℕ} : V k → V k → Prop
  | .inl p,.inl q => rowAdj p q
  | .inl p,.inr c => attaches p c
  | .inr c,.inl p => attaches p c
  | .inr _,.inr _ => False

def graph (k : ℕ) : SimpleGraph (V k) where
  Adj := Adj
  symm := ⟨by
    rintro (a|a) (b|b) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a|a) e
    · change a.val+1=a.val ∨ a.val+1=a.val at e
      omega
    · exact e⟩

instance (k : ℕ) : DecidableRel (graph k).Adj := by
  intro a b
  cases a <;> cases b <;> unfold graph Adj rowAdj attaches <;> infer_instance

def outsidePath (k : ℕ) : SimpleGraph (Out k) := (graph k).comap Sum.inl

private theorem at_middle {k : ℕ} {x y : Out k} {c : Centers k}
    (xy : rowAdj x y) (xc : attaches x c) (yc : attaches y c) : False := by
  rcases xc with ⟨eqx,hx⟩
  rcases yc with ⟨eqy,hy⟩
  unfold rowAdj at xy
  cases b : c.2
  · simp only [b,Bool.false_eq_true,iff_false] at hx hy
    omega
  · simp only [b,iff_true] at hx hy
    omega

theorem triangle_free (k : ℕ) :
    ∀ a b c,(graph k).Adj a b → (graph k).Adj a c → ¬(graph k).Adj b c := by
  rintro (a|a) (b|b) (c|c) ab ac bc
  · change rowAdj a b at ab
    change rowAdj a c at ac
    change rowAdj b c at bc
    unfold rowAdj at *
    omega
  · exact at_middle ab ac bc
  · exact at_middle ac ab bc
  · exact bc
  · exact at_middle bc ab ac
  · exact ac
  · exact ab
  · exact ab

private def pathZero (k : ℕ) (hk : 0<k) : Out k := ⟨0,by omega⟩

private theorem path_reach (k : ℕ) (hk : 0<k) (q : Out k) :
    (outsidePath k).Reachable q (pathZero k hk) := by
  induction h : q.val using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases Z : q.val=0
    · have eq : q=pathZero k hk := Fin.ext Z
      subst q
      exact .rfl
    · let p : Out k := ⟨q.val-1,by have hq := q.isLt; omega⟩
      have pLess : p.val<n := by dsimp [p]; omega
      have e : (outsidePath k).Adj q p := by
        change q.val+1=p.val ∨ p.val+1=q.val
        right
        dsimp [p]
        omega
      exact e.reachable.trans (ih p.val pLess p rfl)

private def home {k : ℕ} (c : Centers k) : Out k :=
  ⟨3*c.1.val+(if c.2 then 1 else 0),by have h := c.1.isLt; cases c.2 <;> simp <;> omega⟩
private theorem home_edge {k : ℕ} (c : Centers k) : attaches (home c) c := by
  unfold attaches
  cases h : c.2
  · simp only [home,h,Bool.false_eq_true,if_false,iff_false]
    omega
  · simp only [home,h,if_true,iff_true]
    omega

theorem connected (k : ℕ) (hk : 0<k) : (graph k).Connected := by
  let root : V k := .inl (pathZero k hk)
  let f : outsidePath k →g graph k := ⟨Sum.inl,fun h=>h⟩
  have path (x : V k) : (graph k).Reachable x root := by
    rcases x with q|c
    · exact (path_reach k hk q).map f
    · have e : (graph k).Adj (.inr c) (.inl (home c)) := home_edge c
      exact e.reachable.trans ((path_reach k hk (home c)).map f)
  let _ : Nonempty (V k) := ⟨root⟩
  exact ⟨fun x y=>(path x).trans (path y).symm⟩

def D (k : ℕ) : Finset (V k) := univ.map ⟨Sum.inr,Sum.inr_injective⟩
theorem mem_D_center {k : ℕ} (c : Centers k) : Sum.inr c∈D k :=
  mem_map.mpr ⟨c,mem_univ _,rfl⟩
theorem outside_not_mem {k : ℕ} (p : Out k) : Sum.inl p∉D k := by
  intro h
  obtain ⟨q,_,e⟩ := mem_map.mp h
  change (Sum.inr q : V k)=Sum.inl p at e
  cases e

theorem D_card (k : ℕ) : (D k).card=2*k := by
  rw [D,card_map,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

def OuterDominates {W : Type*} (G : SimpleGraph W) (S : Finset W) : Prop :=
  (∀ x∉S,∃ y∈S,G.Adj x y) ∧ (G.induce {x|x∉S}).Connected

theorem D_outer (k : ℕ) (hk : 0<k) : OuterDominates (graph k) (D k) := by
  constructor
  · rintro (q|c) nq
    · let j : Fin k := ⟨q.val/3,by have h := q.isLt; omega⟩
      let c : Centers k := (j,decide (q.val%3=1))
      refine ⟨Sum.inr c,mem_D_center c,?_⟩
      change q.val/3=j.val ∧ (q.val%3=1 ↔ decide (q.val%3=1)=true)
      simp [j]
    · exact (nq (mem_D_center c)).elim
  · let T : Set (V k) := {x|x∉D k}
    let F : outsidePath k →g (graph k).induce T :=
      ⟨fun q=>⟨.inl q,outside_not_mem q⟩,fun h=>h⟩
    let root : T := F (pathZero k hk)
    have reach (x : T) : ((graph k).induce T).Reachable x root := by
      obtain ⟨x,hx⟩ := x
      rcases x with p|c
      · exact (path_reach k hk p).map F
      · exact (hx (mem_D_center c)).elim
    let _ : Nonempty T := ⟨root⟩
    exact ⟨fun x y=>(reach x).trans (reach y).symm⟩

def height {k : ℕ} : V k→ℕ
  | .inl p => p.val+1
  | .inr c => 3*c.1.val+(if c.2 then if c.1.val=0 then 1 else 3 else 2)

private theorem attach_height {k : ℕ} {p : Out k} {c : Centers k} (h : attaches p c) :
    height (.inl p)≤height (.inr c)+1 ∧ height (.inr c)≤height (.inl p)+1 := by
  rcases h with ⟨eq,g⟩
  unfold height
  cases b : c.2
  · simp only [b,if_false,Bool.false_eq_true,iff_false] at g ⊢
    omega
  · simp only [b,if_true,iff_true] at g ⊢
    split <;> omega

theorem edge_height {k : ℕ} {a b : V k} (e : (graph k).Adj a b) :
    height b≤height a+1 := by
  rcases a with x|x <;> rcases b with y|y
  · change rowAdj x y at e
    change y.val+1≤x.val+1+1
    unfold rowAdj at e
    omega
  · exact (attach_height e).2
  · exact (attach_height e).1
  · exact e.elim

theorem walk_height {k : ℕ} {a b : V k} (p : (graph k).Walk a b) :
    height b≤height a+p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have step := edge_height h
    simp only [Walk.length_cons]
    omega

theorem large_diameter (k : ℕ) (hk : 2≤k) : 3*k-1≤(graph k).diam := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨k-1,by omega⟩
  let a : V k := .inr (i,true)
  let b : V k := .inr (j,true)
  have ha : height a=1 := rfl
  have hb : height b=3*k := by
    have h : k-1≠0 := by omega
    simp only [b,j,height,if_true,h,if_false]
    omega
  have cn := connected k (by omega)
  obtain ⟨p,ep⟩ := cn.exists_walk_length_eq_dist a b
  have w := walk_height p
  rw [ha,hb,ep] at w
  have _ : Nonempty (V k) := ⟨a⟩
  have f : (graph k).ediam≠⊤ := (connected_iff_ediam_ne_top (G:=graph k)).mp cn
  exact (show 3*k-1≤(graph k).dist a b by omega).trans (dist_le_diam f)

noncomputable def gamma {W : Type*} (G : SimpleGraph W) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset W,OuterDominates G S ∧ S.card=n}

private def centerCovers {k : ℕ} (c : Centers k) (x : V k) : Prop :=
  x=Sum.inr c ∨ (graph k).Adj x (Sum.inr c)

private theorem center_unique {k : ℕ} {a b : Centers k} {x : V k}
    (ha : centerCovers a x) (hb : centerCovers b x) : a=b := by
  rcases x with p|c
  · have extract {t : Centers k} (h : centerCovers t (.inl p)) : attaches p t := by
      rcases h with h|h
      · cases h
      · exact h
    have h1 := extract ha
    have h2 := extract hb
    apply Prod.ext
    · exact Fin.ext (h1.1.symm.trans h2.1)
    · have E := h1.2.symm.trans h2.2
      cases hA : a.2 <;> cases hB : b.2 <;> simp_all
  · rcases ha with ea|ea
    · rcases hb with eb|eb
      · exact Sum.inr.inj (ea.symm.trans eb)
      · exact eb.elim
    · exact ea.elim

theorem any_dominating_large (k : ℕ) {S : Finset (V k)}
    (dom : ∀ x∉S,∃ y∈S,(graph k).Adj x y) : 2*k≤S.card := by
  classical
  have choose (c : Centers k) : ∃ x : (S : Set (V k)),centerCovers c x.val := by
    by_cases h : Sum.inr c∈S
    · exact ⟨⟨.inr c,h⟩,Or.inl rfl⟩
    · obtain ⟨x,hx,ad⟩ := dom _ h
      exact ⟨⟨x,hx⟩,Or.inr ad.symm⟩
  let f (c : Centers k) := (choose c).choose
  have inj : Function.Injective f := by
    intro a b eq
    have h := (choose a).choose_spec
    have g := (choose b).choose_spec
    have E : ((choose a).choose : (S : Set (V k)))=(choose b).choose := eq
    exact center_unique h (E.symm ▸ g)
  have sz := Fintype.card_le_of_injective f inj
  change Fintype.card (Centers k) ≤ Fintype.card ↥S at sz
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at sz
  omega

theorem exact_gamma (k : ℕ) (hk : 0<k) : gamma (graph k)=2*k := by
  have w : (2*k)∈{n : ℕ | ∃ S : Finset (V k),OuterDominates (graph k) S ∧ S.card=n} :=
    ⟨D k,D_outer k hk,D_card k⟩
  have h : gamma (graph k)≤2*k := Nat.sInf_le w
  have n : 2*k≤gamma (graph k) := by
    have mem := Nat.sInf_mem ⟨_,w⟩
    change ∃ S : Finset (V k),OuterDominates (graph k) S ∧ S.card=gamma (graph k) at mem
    obtain ⟨S,d,e⟩ := mem
    rw [←e]
    exact any_dominating_large k d.1
  exact le_antisymm h n

theorem counterexample_family (k : ℕ) (hk : 4≤k) :
    (graph k).Connected ∧
    (∀ a b c,(graph k).Adj a b→(graph k).Adj a c→¬(graph k).Adj b c) ∧
    2≤Fintype.card (V k) ∧
    gamma (graph k)=2*k ∧ gamma (graph k)+2<(graph k).diam := by
  refine ⟨connected k (by omega),triangle_free k,?_,exact_gamma k (by omega),?_⟩
  · simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    omega
  · rw [exact_gamma k (by omega)]
    have t := large_diameter k (by omega)
    omega

#print axioms exact_gamma
#print axioms counterexample_family
end OuterDiameter
