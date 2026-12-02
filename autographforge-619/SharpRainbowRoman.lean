import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-! AutoGraphForge normalized 619. GraphCalc permits at most one colour at each
vertex. Roman-zero vertices choose exactly one Roman-2 defender. A defender
with k charges may be left blank, since its k private charges may be assigned
the k different colours. A defender with fewer charges costs at most k even
when every vertex of the corresponding star is coloured. -/
namespace SharpRainbowRoman
open Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Roman (f : V → ℕ) : Prop :=
  (∀ x, f x ≤ 2) ∧ ∀ x, f x=0 → ∃ y, G.Adj x y ∧ f y=2

def Rainbow {k : ℕ} (r : V → Option (Fin k)) : Prop :=
  ∀ x, r x=none → ∀ i, ∃ y, G.Adj x y ∧ r y=some i

def weight {k : ℕ} (r : V → Option (Fin k)) := (univ.filter fun x => r x≠none).card

noncomputable def rainbowNumber (k : ℕ) :=
  sInf {n | ∃ r : V → Option (Fin k), Rainbow G r ∧ weight r=n}
noncomputable def romanNumber :=
  sInf {n | ∃ f : V → ℕ, Roman G f ∧ (∑ x, f x)=n}

theorem transform {k : ℕ} (hk : 0<k) (hd : ∀ x, G.degree x ≤ k)
    (f : V → ℕ) (hf : Roman G f) :
    ∃ r : V → Option (Fin k), Rainbow G r ∧
        weight r ≤ (univ.filter fun x => f x=1).card + k*(univ.filter fun x => f x=2).card := by
  classical
  let L (n : ℕ) := univ.filter fun x => f x=n
  let own (v : V) := if h : f v=0 then (hf.2 v h).choose else v
  have prop (v : V) (h : f v=0) : G.Adj v (own v) ∧ f (own v)=2 := by
    simpa [own,h] using (hf.2 v h).choose_spec
  let J (x : V) := (L 0).filter fun z => own z=x
  have spec {x z : V} (h : z∈J x) : f z=0 ∧ own z=x := by simpa [J,L] using h
  have bound (x : V) : (J x).card≤k := by
    apply le_trans _ (hd x)
    change (J x).card ≤ (G.neighborFinset x).card
    apply card_le_card
    intro z hz
    obtain ⟨h0,he⟩ := spec hz
    apply (G.mem_neighborFinset x z).mpr
    simpa only [he] using (prop z h0).1.symm
  let U := (L 2).filter fun x => (J x).card=k
  have uspec {x : V} (h : x∈U) : f x=2 ∧ (J x).card=k := by simpa [U,L] using h
  let eqv (x : V) (h : x∈U) : ↥(J x) ≃ Fin k :=
    Fintype.equivFinOfCardEq (by simpa using (uspec h).2)
  let color (z : V) : Fin k :=
    if h : own z∈U ∧ z∈J (own z) then eqv (own z) h.1 ⟨z,h.2⟩ else ⟨0,hk⟩
  let r (z : V) : Option (Fin k) := if z∈U then none else some (color z)
  refine ⟨r,?_,?_⟩
  · intro x hr i
    have hu : x∈U := by by_contra hn; simp [r,hn] at hr
    let w := (eqv x hu).symm i
    obtain ⟨h0,he⟩ := spec w.2
    have hnu : w.val∉U := fun hh => by have := (uspec hh).1; omega
    refine ⟨w.val,?_,?_⟩
    · simpa only [he] using (prop w.val h0).1.symm
    have aux (y : V) (ey : y=x) (hy : y∈U) (hw : w.val∈J y) :
        eqv y hy ⟨w.val,hw⟩=i := by subst y; exact (eqv x hu).apply_symm_apply _
    have good : own w.val∈U ∧ w.val∈J (own w.val) := by rw [he]; exact ⟨hu,w.2⟩
    simp only [r,if_neg hnu,Option.some.injEq,color,dif_pos good]
    exact aux _ he good.1 good.2
  · have total : ∑ x ∈ L 2,(J x).card = (L 0).card := by
      dsimp only [J]
      rw [sum_card_fiberwise_eq_card_filter (L 0) (L 2) own]
      congr 1
      apply filter_true_of_mem
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(prop z (mem_filter.mp hz).2).2⟩
    have budget : (L 0).card+(L 2).card ≤ k*(L 2).card+U.card := by
      rw [← total]
      have h : ∑ x ∈ L 2, ((J x).card+1) ≤
          ∑ x ∈ L 2, (k + if (J x).card=k then 1 else 0) := by
        apply sum_le_sum; intro x _; have := bound x; split <;> omega
      simpa [U,sum_add_distrib,Nat.mul_comm] using h
    have wa : weight r + U.card = Fintype.card V := by
      have he : univ.filter (fun z => r z≠none) = univ \ U := by
        ext z; by_cases h : z∈U <;> simp [h,r]
      rw [weight,he,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
    have layer (n : ℕ) : (L n).card = ∑ x, if f x=n then 1 else 0 := by simp [L]
    have pop : Fintype.card V = (L 0).card+(L 1).card+(L 2).card := by
      rw [layer,layer,layer,← sum_add_distrib,← sum_add_distrib]
      calc _ = ∑ _x : V, 1 := by simp
           _ = _ := by
             apply sum_congr rfl; intro x _
             have h := hf.1 x
             have choices : f x=0 ∨ f x=1 ∨ f x=2 := by omega
             rcases choices with h0|h1|h2 <;> simp_all
    change weight r ≤ (L 1).card + k*(L 2).card
    omega

theorem rainbow_roman {k : ℕ} (hk : 2≤k) (hd : ∀ x, G.degree x ≤ k) :
    2*rainbowNumber G k ≤ k*romanNumber G := by
  classical
  let top (_ : V) := 1
  obtain ⟨f,hf,hw⟩ := Nat.sInf_mem (s:={n | ∃ f : V → ℕ, Roman G f ∧ (∑ x, f x)=n})
    ⟨_,top,by simp [Roman,top],rfl⟩
  obtain ⟨r,hr,hcost⟩ := transform G (by omega : 0<k) hd f hf
  have low := Nat.sInf_le (s:={n | ∃ r : V → Option (Fin k), Rainbow G r ∧ weight r=n}) ⟨r,hr,rfl⟩
  change rainbowNumber G k ≤ weight r at low
  let L (n : ℕ) := univ.filter fun x => f x=n
  have layer (n : ℕ) : (L n).card = ∑ x, if f x=n then 1 else 0 := by simp [L]
  have wt : (∑ x, f x) = (L 1).card+2*(L 2).card := by
    rw [layer,layer,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro x _
    have h := hf.1 x
    have choices : f x=0 ∨ f x=1 ∨ f x=2 := by omega
    rcases choices with h0|h1|h2 <;> simp_all
  change weight r ≤ (L 1).card + k*(L 2).card at hcost
  change (∑ x, f x) = romanNumber G at hw
  rw [← hw,wt]
  calc _ ≤ 2*((L 1).card+k*(L 2).card) := Nat.mul_le_mul_left _ (low.trans hcost)
       _ ≤ _ := by have := Nat.mul_le_mul_right (L 1).card hk; nlinarith
theorem normalized_619 (hd : ∀ x, G.degree x ≤ 3) : 2*rainbowNumber G 3 ≤ 3*romanNumber G :=
  rainbow_roman G (by decide) hd

/-- For every k the sharpness witness is the connected k-leaf star. -/
def star (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj x y := (x=none ∧ y≠none) ∨ (x≠none ∧ y=none)
  symm := ⟨by grind⟩
  loopless := ⟨by grind⟩

instance starDecidable (k : ℕ) : DecidableRel (star k).Adj := fun x y =>
  inferInstanceAs (Decidable ((x=none ∧ y≠none) ∨ (x≠none ∧ y=none)))

theorem star_sharp {k : ℕ} (hk : 2≤k) :
    (star k).Connected ∧ (∀ x, (star k).degree x ≤ k) ∧
    rainbowNumber (star k) k=k ∧ romanNumber (star k)=2 := by
  classical
  have hd (x) : (star k).degree x ≤ k := by
    have := (star k).degree_lt_card_verts x
    simp only [Fintype.card_option,Fintype.card_fin] at this
    omega
  have cnn : (star k).Connected := by
    apply ((star k).connected_iff_exists_forall_reachable).mpr
    refine ⟨none,?_⟩
    intro w
    cases w with
    | none => exact SimpleGraph.Reachable.refl _
    | some i => exact SimpleGraph.Adj.reachable (by simp [star])
  have top : Roman (star k) (fun x => if x=none then 2 else 0) := by
    constructor
    · intro x; cases x <;> simp
    · intro x hx; cases x with
      | none => simp at hx
      | some i => exact ⟨none,by simp [star],by simp⟩
  have ru := Nat.sInf_le (s:={n | ∃ f : Option (Fin k) → ℕ, Roman (star k) f ∧ (∑ x, f x)=n})
    ⟨_,top,show (∑ x : Option (Fin k), if x=none then 2 else 0)=2 by simp⟩
  change romanNumber (star k) ≤ 2 at ru
  have triv : Rainbow (star k) (fun x => x) := by
    rintro x rfl i
    exact ⟨some i,by simp [star],rfl⟩
  obtain ⟨r,hr,hw⟩ := Nat.sInf_mem (s:={n | ∃ r : Option (Fin k) → Option (Fin k),
      Rainbow (star k) r ∧ weight r=n}) ⟨_,_,triv,rfl⟩
  change weight r = rainbowNumber (star k) k at hw
  have forced (x : Fin k) : r (some x)≠none := by
    intro h
    let a : Fin k := ⟨0,by omega⟩
    let b : Fin k := ⟨1,by omega⟩
    have cf (i : Fin k) : r none=some i := by
      obtain ⟨y,hy,hi⟩ := hr _ h i
      have ey : y=none := by simpa [star] using hy
      simpa only [ey] using hi
    have hab := Option.some.inj ((cf a).symm.trans (cf b))
    have := congrArg Fin.val hab
    simp [a,b] at this
  have bound : k≤weight r := by
    let em : Fin k ↪ Option (Fin k) := ⟨some,Option.some_injective _⟩
    have hsub : univ.map em ⊆ univ.filter (fun x => r x ≠ none) := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_univ _,forced i⟩
    simpa [weight] using card_le_card hsub
  have g := rainbow_roman (star k) hk hd
  refine ⟨cnn,hd,?_,?_⟩
  · have := Nat.mul_le_mul_left k ru
    omega
  · by_contra hb
    have hu : romanNumber (star k) ≤ 1 := by omega
    have hu' := Nat.mul_le_mul_left k hu
    simp only [Nat.mul_one] at hu'
    omega

#print axioms transform
#print axioms normalized_619
#print axioms star_sharp
end SharpRainbowRoman
