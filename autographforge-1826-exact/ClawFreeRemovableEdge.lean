import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

namespace ClawFreeRemovableEdge
open SimpleGraph
universe u
variable {V : Type u}

def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ v a b c,G.Adj v a → G.Adj v b → G.Adj v c →
    a≠b → a≠c → b≠c → ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False

private theorem reach_closed {G : SimpleGraph V} {S : V→Prop}
    (closed : ∀ x y,G.Adj x y → S x → S y) {x y : V}
    (r : G.Reachable x y) (h : S x) : S y := by
  have z := (reachable_iff_reflTransGen x y).mp r
  clear r
  induction z with
  | refl => exact h
  | tail _ e ih => exact closed _ _ e ih

private theorem crossing {G : SimpleGraph V} (conn : G.Connected)
    {S : V→Prop} {x y : V} (hx : S x) (hy : ¬S y) :
    ∃ a b,S a ∧ ¬S b ∧ G.Adj a b := by
  classical
  by_contra! h
  have closed (a b : V) (ab : G.Adj a b) (ha : S a) : S b := by
    by_contra hb
    exact h a b ha hb ab
  exact hy (reach_closed closed (conn.preconnected x y) hx)

def Spine (G : SimpleGraph V) (l : List V) : Prop := l.Nodup ∧ l.IsChain G.Adj

private theorem length_three [Fintype V] {G : SimpleGraph V} (conn : G.Connected)
    (sz : 3≤Fintype.card V) : ∃ l : List V,l.length=3 ∧ Spine G l := by
  classical
  have nz : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := nz
  have h : ({a}:Finset V).card < (Finset.univ : Finset V).card := by simpa using (show 1<Fintype.card V by omega)
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  obtain ⟨x,y,xa,yn,xy⟩ := crossing conn (S:=fun v=>v=a) (x:=a) (y:=b)
    rfl (by simpa using hb)
  subst x
  have sz' : ({a,y}:Finset V).card < (Finset.univ : Finset V).card := by
    have p := Finset.card_insert_le a ({y}:Finset V)
    simp at p
    simpa using (p.trans_lt (by omega : 2<Fintype.card V))
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card sz'
  obtain ⟨r,w,hr,hw,rw⟩ := crossing conn (S:=fun v=>v=a ∨ v=y) (x:=a) (y:=z)
    (.inl rfl) (by simpa using hz)
  have wa : w≠a := fun e=>hw (.inl e)
  have wy : w≠y := fun e=>hw (.inr e)
  rcases hr with t|t
  · subst r
    refine ⟨[w,a,y],rfl,?_⟩
    exact ⟨by simp [wa,wy,Ne.symm yn],by simpa using And.intro rw.symm xy⟩
  · subst r
    refine ⟨[w,y,a],rfl,?_⟩
    exact ⟨by simp [wa,wy,yn],by simpa using And.intro rw.symm xy.symm⟩

private theorem longest [Fintype V] {G : SimpleGraph V} (conn : G.Connected)
    (sz : 3≤Fintype.card V) :
    ∃ (a b c : V) (tail : List V),Spine G (a::b::c::tail) ∧
      ∀ l,Spine G l → l.length≤(a::b::c::tail).length := by
  classical
  let P (n : ℕ) := ∃ l : List V,l.length=n ∧ Spine G l
  let n := Nat.findGreatest P (Fintype.card V)
  have ex3 : P 3 := length_three conn sz
  have ge : 3≤n := Nat.le_findGreatest sz ex3
  obtain ⟨l,ln,back⟩ := Nat.findGreatest_spec sz ex3
  rcases l with _|⟨a,_|⟨b,_|⟨c,tail⟩⟩⟩
  · simp at ln; omega
  · simp at ln; omega
  · simp at ln; omega
  · refine ⟨a,b,c,tail,back,fun l gl=>?_⟩
    rw [ln]
    exact Nat.le_findGreatest gl.1.length_le_card ⟨l,rfl,gl⟩

def Remaining (a b : V) : Set V := {v|v≠a ∧ v≠b}

private theorem chain_reachable {G : SimpleGraph V} {R : Set V} {c : V}
    {l : List V} (h : (c::l).IsChain G.Adj) (cR : c∈R) (inR : ∀ x∈l,x∈R) :
    ∀ y : R,y.val∈c::l → (G.induce R).Reachable ⟨c,cR⟩ y := by
  induction l generalizing c with
  | nil =>
    intro y hy
    have e : y=⟨c,cR⟩ := Subtype.ext (by simpa using hy)
    subst y
    exact Reachable.refl _
  | cons d l ih =>
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with hc|hy
    · have e : y=⟨c,cR⟩ := Subtype.ext hc
      subst y
      exact Reachable.refl _
    · have hd : d∈R := inR d (by simp)
      have de : (G.induce R).Adj ⟨c,cR⟩ ⟨d,hd⟩ := (List.isChain_cons_cons.mp h).1
      exact de.reachable.trans (ih (List.isChain_cons_cons.mp h).2 hd (fun x hx=>inR x (by simp [hx])) y hy)

theorem removable [Fintype V] {G : SimpleGraph V} (conn : G.Connected) (cl : ClawFree G)
    (sz : 3≤Fintype.card V) :
    ∃ a b,G.Adj a b ∧ (G.induce (Remaining a b)).Connected := by
  classical
  obtain ⟨a,b,c,t,⟨nod,chain⟩,mx⟩ := longest conn sz
  let R := Remaining a b
  have ab : G.Adj a b := (List.isChain_cons_cons.mp chain).1
  have bc : G.Adj b c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1
  have ctr : (c::t).IsChain G.Adj := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).2
  have ar : a∉b::c::t := (List.nodup_cons.mp nod).1
  have br : b∉c::t := (List.nodup_cons.mp (List.nodup_cons.mp nod).2).1
  have range (x : V) (hx : x∈c::t) : x∈R := by
    constructor
    · intro e; subst x; exact ar (by simp [hx])
    · intro e; subst x; exact br hx
  let root : R := ⟨c,range c (by simp)⟩
  let good (v : V) := ∃ h : v∈R, (G.induce R).Reachable root ⟨v,h⟩
  have on_tail (v : V) (mv : v∈c::t) : good v := by
    refine ⟨range v mv,?_⟩
    exact chain_reachable ctr root.prop (fun x hx=>range x (by simp [hx])) ⟨v,range v mv⟩ mv
  have no_a (x : V) (hx : x∉a::b::c::t) : ¬G.Adj a x := by
    intro ax
    have e : Spine G (x::a::b::c::t) :=
      ⟨List.nodup_cons.mpr ⟨hx,nod⟩,List.isChain_cons_cons.mpr ⟨ax.symm,chain⟩⟩
    have q := mx _ e
    simp only [List.length_cons] at q
    omega
  have no_b (x : V) (hr : x∈R) (bad : ¬good x) : ¬ G.Adj b x := by
    intro bx
    have nTail : x∉c::t := fun hx=>bad (on_tail x hx)
    have hx : x∉a::b::c::t := by simp [hr.1,hr.2,nTail]
    have x_c : x≠c := fun e=>nTail (by simp [e])
    have ax : ¬G.Adj a x := no_a x hx
    have cx : ¬G.Adj c x := by
      intro e
      exact bad ⟨hr,(show (G.induce R).Adj root ⟨x,hr⟩ from e).reachable⟩
    have ac : G.Adj a c := by
      by_contra nc
      exact cl b a c x ab.symm bc bx (by
        intro e; subst c; exact ar (by simp)) hr.1.symm x_c.symm nc ax cx
    have spl : Spine G (x::b::a::c::t) := by
      refine ⟨List.nodup_cons.mpr ⟨?_,?_⟩,?_⟩
      · simp [hr.1,hr.2,nTail]
      · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun m=>ar (by simp [m]),
          (List.nodup_cons.mp (List.nodup_cons.mp nod).2).2⟩⟩
        intro m
        rcases List.mem_cons.mp m with e|m
        · exact ab.ne.symm e
        · exact br m
      · exact List.isChain_cons_cons.mpr ⟨bx.symm,
          List.isChain_cons_cons.mpr ⟨ab.symm,List.isChain_cons_cons.mpr ⟨ac,ctr⟩⟩⟩
    have q := mx _ spl
    simp only [List.length_cons] at q
    omega
  let Q (x : V) := x=a ∨ x=b ∨ good x
  have qclosed (x y : V) (e : G.Adj x y) (qx : Q x) : Q y := by
    by_cases ay : y=a
    · exact Or.inl ay
    by_cases by' : y=b
    · exact Or.inr (Or.inl by')
    have yr : y∈R := ⟨ay,by'⟩
    apply Or.inr; apply Or.inr
    rcases qx with rfl|rfl|⟨xr,xr'⟩
    · by_contra bad
      exact no_a y (by simp [ay,by',show y∉c::t from fun h=>bad (on_tail y h)]) e
    · by_contra bad
      exact no_b y yr bad e
    · exact ⟨yr,xr'.trans (show (G.induce R).Adj ⟨x,xr⟩ ⟨y,yr⟩ from e).reachable⟩
  have found (v : R) : (G.induce R).Reachable root v := by
    have q := reach_closed qclosed (conn.preconnected c v.val) (Or.inr (Or.inr (on_tail c (by simp))))
    rcases q with e|e|⟨_,r⟩
    · exact (v.prop.1 e).elim
    · exact (v.prop.2 e).elim
    · exact r
  refine ⟨a,b,ab,?_⟩
  let _ : Nonempty R := ⟨root⟩
  exact ⟨fun v w=> (found v).symm.trans (found w)⟩

#print axioms removable
end ClawFreeRemovableEdge
