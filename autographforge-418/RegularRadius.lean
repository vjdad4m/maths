import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Normalized AutoGraphForge row 418. A clique blow-up of an even cycle.
Put q=m+2 and t=s+1. The radius is (3q−1)t, and the sub-total domination
number is 2qt. In particular no multiplicative replacement constant <3/2
can hold on regular graphs. -/
namespace RegularRadius
open Finset SimpleGraph
abbrev q (m : ℕ) := m+2
abbrev d (m s : ℕ) := (3*m+5)*s+3*m+5
abbrev n (m s : ℕ) := (d m s + d m s-3)+3
abbrev I (m s : ℕ) := Fin (n m s)
abbrev V (m s : ℕ) := I m s × Fin (q m)
abbrev C (m s : ℕ) := cycleGraph (n m s)
theorem order_base (m s : ℕ) : n m s = 2*d m s := by dsimp [n,d]; omega
theorem half (m s : ℕ) : d m s = (3*m+5)*(s+1) := by simp [d,Nat.mul_add,Nat.add_assoc]

def G (m s : ℕ) : SimpleGraph (V m s) where
  Adj x y := (C m s).Adj x.1 y.1 ∨ (x.1=y.1 ∧ x.2≠y.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.1.symm,Ne.symm h.2⟩)⟩
  loopless := ⟨fun _ => by simp⟩
instance {m s : ℕ} : DecidableRel (G m s).Adj := fun x y =>
  inferInstanceAs (Decidable ((C m s).Adj x.1 y.1 ∨ (x.1=y.1 ∧ x.2≠y.2)))

theorem regular (m s : ℕ) (x : V m s) : (G m s).degree x=3*m+5 := by
  let A := (C m s).neighborFinset x.1 ×ˢ (univ : Finset (Fin (q m)))
  let B := {x.1} ×ˢ (univ.erase x.2)
  have he : (G m s).neighborFinset x = A ∪ B := by
    ext ⟨i,j⟩
    rw [mem_neighborFinset]
    simp [A,B,G,mem_neighborFinset,eq_comm]; grind
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ ha hb
    have h := (mem_product.mp ha).1
    rw [mem_singleton.mp (mem_product.mp hb).1] at h
    exact (C m s).loopless.irrefl _ (((C m s).mem_neighborFinset _ _).mp h)
  change ((G m s).neighborFinset x).card=_
  rw [he,card_union_of_disjoint hd]
  dsimp only [A,B]
  simp only [card_product,card_univ,Fintype.card_fin,card_singleton,one_mul,card_erase_of_mem (mem_univ x.2)]
  change (C m s).degree x.1 * q m + (q m-1)=_
  rw [cycleGraph_degree_three_le]; dsimp [q]; omega

private def negHom (m s : ℕ) : G m s →g G m s where
  toFun x := (-x.1,x.2)
  map_rel' := by
    intro x y h
    rcases h with ha|⟨he,hne⟩
    · left; rw [cycleGraph_adj] at ha ⊢
      simpa only [neg_sub_neg] using ha.symm
    · exact Or.inr ⟨congrArg Neg.neg he,hne⟩

private theorem ascending (m s : ℕ) (t : ℕ) (ht : t<n m s) (b : Fin (q m)) (hb : t=0 → b=0) :
    ∃ p : (G m s).Walk (0,0) (⟨t,ht⟩,b), p.length=t := by
  induction t generalizing b with
  | zero => obtain rfl := hb rfl; exact ⟨.nil,rfl⟩
  | succ t ih =>
    have ht' : t<n m s := by omega
    obtain ⟨w,hw⟩ := ih ht' 0 (fun _ => rfl)
    have h : (G m s).Adj (⟨t,ht'⟩,0) (⟨t+1,ht⟩,b) := by
      left; apply cycleGraph_adj'.mpr; right
      rw [Fin.sub_val_of_le (by exact Nat.le_succ t)]; simp
    exact ⟨w.append h.toWalk,by simp [hw]⟩

private theorem route (m s : ℕ) (x : V m s) :
    ∃ p : (G m s).Walk (0,0) x, p.length ≤ d m s := by
  rcases x with ⟨i,b⟩
  by_cases hz : i=0
  · subst i; by_cases h : b=0
    · subst b; exact ⟨.nil,by simp⟩
    · have ha : (G m s).Adj (0,0) (0,b) := Or.inr ⟨rfl,Ne.symm h⟩
      exact ⟨ha.toWalk,by simp [d]⟩
  by_cases low : i.val ≤ d m s
  · obtain ⟨w,hw⟩ := ascending m s i.val i.isLt b (fun he => False.elim (hz (Fin.ext he)))
    exact ⟨w,hw.le.trans low⟩
  · have nonneg : -i≠0 := by simpa using hz
    obtain ⟨w,hw⟩ := ascending m s (-i).val (-i).isLt b (fun he => False.elim (nonneg (Fin.ext he)))
    have hn : (-i).val ≤ d m s := by
      rw [Fin.val_neg,if_neg hz]; have := order_base m s; omega
    let hmap := w.map (negHom m s)
    have len : hmap.length ≤ d m s := by simpa [hmap,hw] using hn
    have hroute : ∃ p : (G m s).Walk ((negHom m s) (0,0)) ((negHom m s) (-i,b)), p.length ≤ d m s :=
      ⟨hmap,len⟩
    change (∃ p : (G m s).Walk ((-(0 : I m s)),0) (- -i,b), p.length ≤ d m s) at hroute
    rw [neg_zero,neg_neg] at hroute; exact hroute

theorem connected (m s : ℕ) : (G m s).Connected := by
  constructor; intro x y
  obtain ⟨p,_⟩ := route m s x
  obtain ⟨w,_⟩ := route m s y
  exact ⟨p.reverse.append w⟩

private def height {m s} (i : I m s) := min i.val (n m s-i.val)
private theorem lip {m s} {a b : I m s} (ha : (C m s).Adj a b) : height a ≤ height b+1 := by
  have oneDir {i j : I m s} (h : (i-j).val = 1) :
      height i ≤ height j+1 ∧ height j ≤ height i+1 := by
    have hi := i.isLt; have hj := j.isLt
    dsimp [height]
    by_cases hji : j ≤ i
    · rw [Fin.sub_val_of_le hji] at h; omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hji)] at h; omega
  rcases cycleGraph_adj'.mp ha with h|h
  · exact (oneDir h).1
  · exact (oneDir h).2

private theorem edge_lip {m s} (t : I m s) {x y : V m s} (h : (G m s).Adj x y) :
    height (x.1-t) ≤ height (y.1-t)+1 := by
  rcases h with h|⟨he,_⟩
  · apply lip
    rw [cycleGraph_adj] at h ⊢
    simpa [sub_sub_sub_cancel_right] using h
  · rw [he]; omega

noncomputable def eccentricity (m s : ℕ) (x : V m s) := univ.sup (fun y => (G m s).dist x y)
noncomputable def radius (m s : ℕ) := sInf (Set.range (eccentricity m s))

theorem radius_exact (m s : ℕ) : radius m s = d m s := by
  apply le_antisymm
  · apply (Nat.sInf_le (Set.mem_range_self ((0,0) : V m s))).trans
    apply Finset.sup_le; intro v _
    obtain ⟨p,hp⟩ := route m s v; exact (dist_le p).trans hp
  · obtain ⟨x,hx⟩ := Nat.sInf_mem (Set.range_nonempty (eccentricity m s))
    change eccentricity m s x = radius m s at hx
    rw [← hx]
    let antip : I m s := ⟨d m s,by rw [order_base]; dsimp [d]; omega⟩
    let y : V m s := (x.1+antip,x.2)
    have hwalk {u v : V m s} (p : (G m s).Walk u v) :
        height (u.1-x.1) ≤ height (v.1-x.1)+p.length := by
      induction p with
      | nil => simp
      | cons h p ih =>
        have hel := edge_lip x.1 h
        simp only [Walk.length_cons]; omega
    obtain ⟨p,hp⟩ := (connected m s).exists_walk_length_eq_dist y x
    have l := hwalk p
    have ha : height antip=d m s := by dsimp [antip,height]; rw [order_base]; omega
    change height ((x.1+antip)-x.1) ≤ height (x.1-x.1)+p.length at l
    rw [add_sub_cancel_left,ha,sub_self] at l
    have hl : height (0 : I m s)=0 := by simp [height]
    rw [hl,zero_add,hp,dist_comm] at l
    have dl := l
    exact dl.trans (Finset.le_sup (mem_univ y))

def Witness (m s : ℕ) (S : Finset (V m s)) : Prop :=
  Fintype.card (V m s) ≤ ∑ v∈S, (G m s).degree v
noncomputable def subTotal (m s : ℕ) :=
  sInf {n | ∃ S : Finset (V m s), S.card=n ∧ Witness m s S}

theorem order (m s : ℕ) : Fintype.card (V m s)=(3*m+5)*(2*q m*(s+1)) := by
  simp [V,I,order_base,half]; ac_rfl

theorem sub_exact (m s : ℕ) : subTotal m s = 2*q m*(s+1) := by
  let w := 2*q m*(s+1)
  have pop : Fintype.card (V m s)=(3*m+5)*w := order m s
  have hcard : w ≤ (univ : Finset (V m s)).card := by
    rw [card_univ,pop]; nlinarith
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq hcard
  have spec (T : Finset (V m s)) : Witness m s T ↔ w≤T.card := by
    dsimp [Witness]; simp only [regular,sum_const,nsmul_eq_mul,pop]
    change (3*m+5)*w ≤ T.card*(3*m+5) ↔ _
    rw [Nat.mul_comm T.card]
    exact Nat.mul_le_mul_left_iff (by omega)
  let A := {n | ∃ T : Finset (V m s), T.card=n ∧ Witness m s T}
  have hw : w∈A := ⟨S,hs,(spec S).mpr hs.ge⟩
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨T,ht,hT⟩ := Nat.sInf_mem (s:=A) ⟨w,hw⟩
  exact ((spec T).mp hT).trans ht.le

theorem normalized_418_false (s : ℕ) :
    (G 0 s).Connected ∧ (∀ x, (G 0 s).degree x=5) ∧ radius 0 s=5*(s+1) ∧ subTotal 0 s=4*(s+1) ∧
    ¬ radius 0 s ≤ subTotal 0 s := by
  refine ⟨connected ..,regular 0 s,by rw [radius_exact,half],sub_exact ..,?_⟩
  rw [radius_exact,half,sub_exact]; dsimp [q]; omega

/-- A lower bound approaching 3/2 from below; valid for every positive t=m+1. -/
theorem asymptotic (m : ℕ) :
    (3*(m+1)-1)*subTotal m 0 < 2*(m+1)*radius m 0 := by
  rw [sub_exact,radius_exact,half]
  have h : 3*(m+1)-1=3*m+2 := by omega
  rw [h]; dsimp [q]; nlinarith

#print axioms asymptotic
#print axioms regular
#print axioms radius_exact
#print axioms sub_exact
#print axioms normalized_418_false
end RegularRadius
