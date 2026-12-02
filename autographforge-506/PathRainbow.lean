import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

namespace PathRainbow
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Rainbow (f : V → Option Bool) : Prop :=
  ∀ x, f x = none → ∀ c : Bool, ∃ y, G.Adj x y ∧ f y = some c

noncomputable def colors (f : V → Option Bool) : Finset V :=
  univ.filter fun x => f x ≠ none

noncomputable def rainbowNumber :=
  sInf {n : ℕ | ∃ f : V → Option Bool, Rainbow G f ∧ (colors f).card = n}

/-- Maximum over triples of distinct vertices, as in the pinned GraphCalc API. -/
noncomputable def triameter : ℕ :=
  (univ.filter fun p : V × V × V =>
    p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2).sup fun p =>
    G.dist p.1 p.2.1 + G.dist p.2.1 p.2.2 + G.dist p.1 p.2.2

private theorem path_height {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    v.val ≤ u.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b c h w ih =>
    obtain e|e := pathGraph_adj.mp h <;> simp only [Walk.length_cons] <;> omega

private theorem path_connected {n : ℕ} (h : 0<n) : (pathGraph n).Connected := by
  have e : n = n-1+1 := by omega
  exact e.symm ▸ pathGraph_connected (n-1)

private theorem dist_forward {n : ℕ} (a b : Fin n) (hab : a.val ≤ b.val) :
    (pathGraph n).dist a b = b.val - a.val := by
  let G := pathGraph n
  have hcon := path_connected (show 0<n by have := a.isLt; omega)
  obtain ⟨p,hp⟩ := hcon.exists_walk_length_eq_dist a b
  have low := path_height p
  rw [hp] at low
  have up : ∀ s : ℕ, ∀ x y : Fin n, y.val = x.val+s → G.dist x y ≤ s := by
    intro s
    induction s with
    | zero =>
      intro x y he
      have hxy : y=x := Fin.ext (by omega)
      simp [hxy]
    | succ s ih =>
      intro x y hxy
      let z : Fin n := ⟨x.val+1,by have := y.isLt; omega⟩
      have h : G.Adj x z := pathGraph_adj.mpr (Or.inl rfl)
      have hd : G.dist x z = 1 := dist_eq_one_iff_adj.mpr h
      have he := ih z y (by change y.val=x.val+1+s; omega)
      have ht : G.dist x y ≤ G.dist x z + G.dist z y := hcon.dist_triangle
      omega
  have hu : (pathGraph n).dist a b ≤ b.val-a.val := up (b.val-a.val) a b (by omega)
  omega

private theorem dist_path {n : ℕ} (a b : Fin n) :
    (pathGraph n).dist a b = (b.val-a.val)+(a.val-b.val) := by
  rcases le_total a.val b.val with h|h
  · rw [dist_forward a b h]; omega
  · rw [dist_comm,dist_forward b a h]; omega

private theorem triameter_path (m : ℕ) (hm : 1≤m) :
    triameter (pathGraph (2*m+1)) = 4*m := by
  let a : Fin (2*m+1) := ⟨0,by omega⟩
  let b : Fin (2*m+1) := ⟨1,by omega⟩
  let c : Fin (2*m+1) := ⟨2*m,by omega⟩
  have hm' : (a,b,c) ∈ (univ.filter fun p : Fin (2*m+1) × Fin (2*m+1) × Fin (2*m+1) =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change a≠b ∧ b≠c ∧ a≠c
    refine ⟨?_,?_,?_⟩ <;> intro he <;> have he' := congrArg Fin.val he <;> simp [a,b,c] at he' <;> omega
  apply le_antisymm
  · unfold triameter
    apply Finset.sup_le
    rintro ⟨x,y,z⟩ _
    dsimp only
    rw [dist_path,dist_path,dist_path]
    have := x.isLt
    have := y.isLt
    have := z.isLt
    omega
  · have hl := le_sup (f:=fun p : Fin (2*m+1) × Fin (2*m+1) × Fin (2*m+1) =>
      (pathGraph (2*m+1)).dist p.1 p.2.1 + (pathGraph (2*m+1)).dist p.2.1 p.2.2 +
        (pathGraph (2*m+1)).dist p.1 p.2.2) hm'
    have hh : (pathGraph (2*m+1)).dist a b + (pathGraph (2*m+1)).dist b c + (pathGraph (2*m+1)).dist a c ≤ triameter (pathGraph (2*m+1)) := by simpa [triameter] using hl
    rw [dist_path,dist_path,dist_path] at hh
    change 1-0+(0-1)+(2*m-1+(1-2*m))+(2*m-0+(0-2*m)) ≤ _ at hh
    omega

private theorem degree_two {n : ℕ} (x : Fin n) {a b c : Fin n}
    (hx : (pathGraph n).Adj x a) (hy : (pathGraph n).Adj x b)
    (hz : (pathGraph n).Adj x c) : a=b ∨ a=c ∨ b=c := by
  rcases pathGraph_adj.mp hx with hx|hx <;>
  rcases pathGraph_adj.mp hy with hy|hy <;>
  rcases pathGraph_adj.mp hz with hz|hz <;>
  first | exact Or.inl (Fin.ext (by omega)) |
    exact Or.inr (Or.inl (Fin.ext (by omega))) | exact Or.inr (Or.inr (Fin.ext (by omega)))

def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ x a b c, G.Adj x a → G.Adj x b → G.Adj x c →
    a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

theorem path_claw_free (n : ℕ) : ClawFree (pathGraph n) := by
  intro x a b c hx hy hz hab hac hbc
  rcases degree_two x hx hy hz with h|h|h
  · exact (hab h).elim
  · exact (hac h).elim
  · exact (hbc h).elim

private theorem lower_labeling {n : ℕ} (f : Fin n → Option Bool)
    (h : Rainbow (pathGraph n) f) : n ≤ 2*(colors f).card := by
  classical
  let U := univ.filter fun x : Fin n => f x=none
  have predecessor (x : Fin n) (hx : f x=none) :
      ∃ y, y.val+1 = x.val ∧ f y≠none := by
    obtain ⟨a,ha,ha'⟩ := h x hx false
    obtain ⟨b,hb,hb'⟩ := h x hx true
    have hn : a≠b := by intro e; rw [e,hb'] at ha'; contradiction
    rcases pathGraph_adj.mp ha with ha0|ha0
    · rcases pathGraph_adj.mp hb with hb0|hb0
      · exact (hn (Fin.ext (by omega))).elim
      · exact ⟨b,hb0,by simp [hb']⟩
    · exact ⟨a,ha0,by simp [ha']⟩
  choose p hp hpc using fun x : U => predecessor x (mem_filter.mp x.2).2
  let g (x : U) : colors f := ⟨p x,mem_filter.mpr ⟨mem_univ _,hpc x⟩⟩
  have hi : Function.Injective g := by
    intro x y he
    have e : p x=p y := congrArg Subtype.val he
    apply Subtype.ext
    apply Fin.ext
    have hx := hp x
    have hy := hp y
    rw [e] at hx
    omega
  have hc : U.card ≤ (colors f).card := by
    simpa using Fintype.card_le_of_injective g hi
  have ht : U.card+(colors f).card=n := by
    rw [add_comm]
    simpa [U,colors] using (card_filter_add_card_filter_not
      (s:=(univ : Finset (Fin n))) (p:=fun x : Fin n => f x≠none))
  omega

private def alt (m : ℕ) (x : Fin (2*m+1)) : Option Bool :=
  if x.val%2=0 then some (decide (x.val%4=0)) else none

private theorem alt_valid (m : ℕ) : Rainbow (pathGraph (2*m+1)) (alt m) := by
  intro x hx c
  have hodd : x.val % 2 = 1 := by
    by_contra hn
    have hzero : x.val % 2 = 0 := by omega
    simp [alt,hzero] at hx
  have xl := x.isLt
  let a : Fin (2*m+1) := ⟨x.val-1,by omega⟩
  let b : Fin (2*m+1) := ⟨x.val+1,by omega⟩
  have ea : (pathGraph (2*m+1)).Adj x a := pathGraph_adj.mpr (Or.inr (by change x.val-1+1=x.val; omega))
  have eb : (pathGraph (2*m+1)).Adj x b := pathGraph_adj.mpr (Or.inl rfl)
  have ae : a.val%2=0 := by change (x.val-1)%2=0; omega
  have be : b.val%2=0 := by change (x.val+1)%2=0; omega
  have opposite : (a.val%4=0) ↔ ¬ (b.val%4=0) := by
    change ((x.val-1)%4=0) ↔ ¬ ((x.val+1)%4=0)
    omega
  cases c <;> by_cases ha : a.val%4=0
  · exact ⟨b,eb,by simp [alt,be,opposite.mp ha]⟩
  · have hb : b.val%4=0 := by by_contra hb; exact ha (opposite.mpr hb)
    exact ⟨a,ea,by simp [alt,ae,ha]⟩
  · exact ⟨a,ea,by simp [alt,ae,ha]⟩
  · have hb : b.val%4=0 := by by_contra hb; exact ha (opposite.mpr hb)
    exact ⟨b,eb,by simp [alt,be,hb]⟩

private theorem alt_size (m : ℕ) : (colors (alt m)).card=m+1 := by
  let e (x : Fin (m+1)) : Fin (2*m+1) := ⟨2*x.val,by have := x.isLt; omega⟩
  have inj : Function.Injective e := by
    intro x y h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change 2*x.val=2*y.val at hh
    omega
  have eq : colors (alt m) = (univ : Finset (Fin (m+1))).image e := by
    ext x
    simp only [colors,mem_filter,mem_univ,true_and,mem_image]
    change alt m x ≠ none ↔ ∃ z, e z=x
    by_cases h : x.val%2=0
    · simp [alt,h]
      let z : Fin (m+1) := ⟨x.val/2,by have := x.isLt; omega⟩
      exact ⟨z,Fin.ext (by change 2*(x.val/2)=x.val; omega)⟩
    · simp [alt,h]
      intro z hz
      have hv := congrArg Fin.val hz
      change 2*z.val=x.val at hv
      omega
  rw [eq,card_image_of_injective _ inj]
  simp

theorem path_rainbowExact (m : ℕ) :
    rainbowNumber (pathGraph (2*m+1)) = m+1 := by
  let S := {n : ℕ | ∃ f : Fin (2*m+1) → Option Bool,
     Rainbow (pathGraph (2*m+1)) f ∧ (colors f).card = n}
  have hw : m+1 ∈ S := ⟨alt m,alt_valid m,alt_size m⟩
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨f,hf,he⟩ := Nat.sInf_mem (s:=S) ⟨_,hw⟩
  change m+1 ≤ sInf S
  rw [← he]
  have h := lower_labeling f hf
  omega

theorem exact_path_values (m : ℕ) (hm : 1≤m) :
    triameter (pathGraph (2*m+1)) = 4*m ∧
    rainbowNumber (pathGraph (2*m+1)) = m+1 :=
  ⟨triameter_path m hm,path_rainbowExact m⟩

theorem normalized_506_disproof (m : ℕ) (hm : 14≤m) :
    ((23/6 : ℚ) * (rainbowNumber (pathGraph (2*m+1)) : ℚ) - 5/3) <
      (triameter (pathGraph (2*m+1)) : ℚ) := by
  rcases exact_path_values m (by omega) with ⟨ht,hr⟩
  rw [ht,hr]
  have h : (14:ℚ) ≤ (m:ℚ) := by exact_mod_cast hm
  push_cast
  linarith

theorem normalized_1140_disproof (m : ℕ) (hm : 13≤m) :
    ClawFree (pathGraph (2*m+1)) ∧
    ((43/11 : ℚ) * (rainbowNumber (pathGraph (2*m+1)) : ℚ) - 31/11) <
      (triameter (pathGraph (2*m+1)) : ℚ) := by
  refine ⟨path_claw_free _,?_⟩
  rcases exact_path_values m (by omega) with ⟨ht,hr⟩
  rw [ht,hr]
  have h : (13:ℚ) ≤ (m:ℚ) := by exact_mod_cast hm
  push_cast
  linarith

/-- A common counterexample to both fitted inequalities in their defined domain. -/
theorem witness :
    (pathGraph 29).Connected ∧ 1 < Fintype.card (Fin 29) ∧
    ClawFree (pathGraph 29) ∧ triameter (pathGraph 29) = 56 ∧
    rainbowNumber (pathGraph 29) = 15 ∧
    ((23/6 : ℚ) * (rainbowNumber (pathGraph 29) : ℚ) - 5/3) <
      (triameter (pathGraph 29) : ℚ) ∧
    ((43/11 : ℚ) * (rainbowNumber (pathGraph 29) : ℚ) - 31/11) <
      (triameter (pathGraph 29) : ℚ) := by
  obtain ⟨ht, hr⟩ := exact_path_values 14 (by decide)
  exact ⟨path_connected (by decide), by decide, path_claw_free _, ht, hr,
    normalized_506_disproof 14 (by decide), (normalized_1140_disproof 14 (by decide)).2⟩

#print axioms witness
#print axioms exact_path_values
#print axioms normalized_506_disproof
#print axioms normalized_1140_disproof


omit [Fintype V] in
private theorem levels_exist {G : SimpleGraph V} (hcon : G.Connected) {x y : V}
    {i : ℕ} (hi : i ≤ G.dist x y) : ∃ v, G.dist x v = i := by
  obtain ⟨p,hp⟩ := hcon.exists_walk_length_eq_dist x y
  let v := p.getVert i
  have ha := G.dist_le (p.take i)
  have hb := G.dist_le (p.drop i)
  rw [Walk.take_length,hp,Nat.min_eq_left hi] at ha
  rw [Walk.drop_length,hp] at hb
  have ht := hcon.dist_triangle (u:=x) (v:=v) (w:=y)
  change G.dist x v ≤ i at ha
  change G.dist v y ≤ G.dist x y - i at hb
  exact ⟨v,by omega⟩

omit [Fintype V] in
private theorem adjacent_levels {G : SimpleGraph V} (hc : G.Connected) {x v w : V}
    (h : G.Adj v w) : G.dist x w ≤ G.dist x v + 1 ∧ G.dist x v ≤ G.dist x w + 1 := by
  have ht := hc.dist_triangle (u:=x) (v:=v) (w:=w)
  have hu := hc.dist_triangle (u:=x) (v:=w) (w:=v)
  have h1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr h
  have h2 : G.dist w v = 1 := dist_eq_one_iff_adj.mpr h.symm
  omega

/-- The layer bound allows multiplicities: zero vertices receive at least two
units from neighbors. No upper bound on an individual nonnegative integral weight is needed. -/
private theorem weighted_profile_at (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (f : V → ℕ)
    (hf : ∀ x, f x=0 → 2 ≤ ∑ y∈G.neighborFinset x, f y)
    (x y : V) (hxy : G.dist x y=G.diam) :
    G.diam + 2 ≤ 2*(∑ v, f v) ∧
    (4≤G.diam → G.diam+2=2*(∑ v, f v) → ∀ i≤G.diam,
      (∑ v∈univ.filter (fun v => G.dist x v=i), f v) = if i%2=0 then 1 else 0) := by
  classical
  let : Nonempty V := ⟨x⟩
  let d := G.diam
  have xBound (z : V) : G.dist x z ≤ d := G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)
  let F (i : ℕ) := (univ : Finset V).filter fun z => G.dist x z=i
  let A (i : ℕ) := ∑ z∈F i, f z
  let left (i : ℕ) := if i=0 then 0 else A (i-1)
  let B (i : ℕ) := left i + 2*A i + A (i+1)
  let R := range (d+1)
  have size : ∑ i ∈ R, A i = ∑ z, f z := by
    exact sum_fiberwise_of_maps_to (s:=univ) (t:=R) (g:=G.dist x)
      (fun z _ => mem_range.mpr (by have := xBound z; omega)) f
  have emptyAfter : A (d+1)=0 := by
    have H : F (d+1)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have e := (mem_filter.mp hz).2
      have := xBound z
      omega
    simp [A,H]
  have atLayer {i : ℕ} {z : V} (h : G.dist x z=i) : f z≤A i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have localBound : ∀ i∈R, 2≤B i := by
    intro i hi
    have hi' : i≤G.dist x y := by rw [hxy]; exact Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨z,hz⟩ := levels_exist hc hi'
    by_cases hpos : 0 < A i
    · change 2 ≤ left i + 2*A i + A (i+1)
      omega
    have hz0 : f z=0 := by have := atLayer hz; omega
    let N := (G.neighborFinset z).filter fun w => f w≠0
    have HN : 2≤∑ w∈N, f w := by
      have hn : ∑ w∈N, f w = ∑ w∈G.neighborFinset z, f w := by
        apply sum_subset (filter_subset _ _)
        intro w hw hn
        by_contra hh
        exact hn (mem_filter.mpr ⟨hw,hh⟩)
      rw [hn]
      exact hf z hz0
    have slot (w : V) (hw : w∈N) :
        (i≠0 ∧ G.dist x w=i-1) ∨ G.dist x w=i+1 := by
      obtain ⟨hw,hn⟩ := mem_filter.mp hw
      have he := (G.mem_neighborFinset z w).mp hw
      have ⟨h1,h2⟩ := adjacent_levels hc he (x:=x)
      have ne : G.dist x w≠i := by
        intro e
        have := atLayer e
        omega
      omega
    change 2 ≤ left i + 2*A i + A (i+1)
    by_cases hz : i=0
    · have hsub : N ⊆ F (i+1) := by
        intro w hw
        rcases slot w hw with ⟨hne,_⟩|he
        · exact (hne hz).elim
        · exact mem_filter.mpr ⟨mem_univ _,he⟩
      have ht : (∑ w∈N, f w) ≤ A (i+1) := sum_le_sum_of_subset hsub
      omega
    · have hsub : N ⊆ F (i-1) ∪ F (i+1) := by
        intro w hw
        obtain ⟨_,he⟩|he := slot w hw
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,he⟩))
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,he⟩))
      have hdis : Disjoint (F (i-1)) (F (i+1)) := by
        apply Finset.disjoint_left.mpr
        intro w h₁ h₂
        have e₁ := (mem_filter.mp h₁).2
        have e₂ := (mem_filter.mp h₂).2
        omega
      have ht : (∑ w∈N, f w) ≤ ∑ w∈ F (i-1) ∪ F (i+1), f w :=
        sum_le_sum_of_subset hsub
      rw [sum_union hdis] at ht
      change _ ≤ A (i-1)+A (i+1) at ht
      simp only [left,if_neg hz]
      omega
  have pre : (∑ i∈R, left i)+A d = (∑ z, f z) := by
    have hp : (∑ i∈R, left i) = ∑ i∈range d, A i := by
      change (∑ i∈range (d+1), left i) = _
      rw [sum_range_succ']
      simp [left]
    rw [hp,← sum_range_succ]
    exact size
  have post : (∑ i∈R, A (i+1))+A 0 = (∑ z, f z) := by
    have hz : (∑ i∈range (d+2), A i) = (∑ z, f z) := by
      rw [show d+2=d+1+1 by omega,sum_range_succ,emptyAfter,add_zero]
      exact size
    rw [show d+2=d+1+1 by omega,sum_range_succ'] at hz
    exact hz
  have sumB : (∑ i∈R, B i)+A d+A 0 = 4*(∑ z, f z) := by
    have he : (∑ i∈R, B i) = (∑ i∈R, left i)+2*(∑ i∈R, A i)+(∑ i∈R, A (i+1)) := by
      simp only [B,sum_add_distrib,← mul_sum]
    rw [he,size]
    omega
  have low : 2*(d+1) ≤ ∑ i∈R, B i := by
    calc 2*(d+1) = ∑ _i∈R, 2 := by simp [R,Nat.mul_comm]
    _ ≤ _ := sum_le_sum localBound
  have strict : 2*(d+1) < 4*(∑ z, f z) := by
    by_cases hx : f x=0
    · have ha : 2≤A 1 := by
        have hsub : G.neighborFinset x ⊆ F 1 := by
          intro z hz
          exact mem_filter.mpr ⟨mem_univ _,dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x z).mp hz)⟩
        exact (hf x hx).trans (sum_le_sum_of_subset hsub)
      have hf1 : (F 1).Nonempty := by
        by_contra hE
        have h0 : A 1=0 := by simp [A,not_nonempty_iff_eq_empty.mp hE]
        omega
      obtain ⟨z,hz⟩ := hf1
      have he := (mem_filter.mp hz).2
      have h1 : 1∈R := mem_range.mpr (by have := xBound z; omega)
      have hB : 2<B 1 := by
        change 2<left 1+2*A 1+A (1+1)
        omega
      have hsum : (∑ _i∈R, 2) < ∑ i∈R, B i :=
        sum_lt_sum localBound ⟨1,h1,hB⟩
      have ee : (∑ _i∈R, 2) = 2*(d+1) := by simp [R,Nat.mul_comm]
      rw [ee] at hsum
      omega
    · have ha := atLayer (show G.dist x x=0 by simp)
      omega
  refine ⟨show d+2≤2*(∑ z, f z) by omega, ?_⟩
  intro hd heq i hi
  change 4≤d at hd
  change d+2=2*(∑ z, f z) at heq
  change i≤d at hi
  let E (j : ℕ) := B j - 2
  have Etotal : (∑ j∈R, E j)+A d+A 0=2 := by
    have e : (∑ j∈R, E j)+2*(d+1) = ∑ j∈R, B j := by
      have hh : (∑ _j∈R, 2) = 2*(d+1) := by simp [R,Nat.mul_comm]
      rw [← hh,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have := localBound j hj
      change B j - 2 + 2 = B j
      omega
    omega
  have memR {j : ℕ} (hj : j≤d) : j∈R := mem_range.mpr (by omega)
  have excess₁ (h : A 0=0) : 2≤E 1 := by
    have hb := localBound 0 (memR (by omega))
    change 2 ≤ left 0 + 2*A 0 + A (0+1) at hb
    simp [left,h] at hb
    change 2≤left 1+2*A 1+A (1+1)-2
    omega
  have excess₂ (h : A d=0) : 2≤E (d-1) := by
    have hb := localBound d (memR le_rfl)
    change 2 ≤ left d + 2*A d + A (d+1) at hb
    simp [left,show d≠0 by omega,h,emptyAfter] at hb
    change 2≤left (d-1)+2*A (d-1)+A (d-1+1)-2
    omega
  have endpoints : A 0=1 ∧ A d=1 := by
    have h1 : A 0≠0 := by
      intro h
      have ht := excess₁ h
      have e : E 1≤∑ j∈R, E j := single_le_sum (fun _ _ => Nat.zero_le _) (memR (by omega))
      have hh : A d=0 := by omega
      have h₂ := excess₂ hh
      have hex : (∑ j∈({1,d-1}:Finset ℕ), E j) ≤ ∑ j∈R, E j := by
        apply sum_le_sum_of_subset
        intro j hj
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl|rfl <;> exact memR (by omega)
      simp [show 1≠d-1 by omega] at hex
      omega
    have h2 : A d≠0 := by
      intro h
      have ht := excess₂ h
      have e : E (d-1)≤∑ j∈R,E j := single_le_sum (fun _ _ => Nat.zero_le _) (memR (by omega))
      omega
    omega
  have bTwo (j : ℕ) (hj : j≤d) : B j=2 := by
    have e : E j≤∑ t∈R, E t := single_le_sum (fun _ _ => Nat.zero_le _) (memR hj)
    have hL := localBound j (memR hj)
    have hZero : E j=0 := by obtain ⟨_,_⟩ := endpoints; omega
    change B j-2=0 at hZero
    omega
  have base₁ : A 1=0 := by
    have h := bTwo 0 (by omega)
    simp [B,left,endpoints.1] at h
    exact h
  change A i = _
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h0 : i=0
    · simpa [h0] using endpoints.1
    by_cases h1 : i=1
    · simpa [h1] using base₁
    have hc₁ := ih (i-1) (by omega) (by omega)
    have hc₂ := ih (i-2) (by omega) (by omega)
    have hstep := bTwo (i-1) (by omega)
    have hi0 : i-1≠0 := by omega
    have him : i-1-1=i-2 := by omega
    have hip : i-1+1=i := by omega
    simp only [B,left,if_neg hi0,him,hip] at hstep
    by_cases hpar : i%2=0
    · have hp₁ : (i-1)%2≠0 := by omega
      have hp₂ : (i-2)%2=0 := by omega
      simp only [if_neg hp₁] at hc₁
      simp only [if_pos hp₂] at hc₂
      simp only [if_pos hpar]
      omega
    · have hp₁ : (i-1)%2=0 := by omega
      have hp₂ : (i-2)%2≠0 := by omega
      simp only [if_pos hp₁] at hc₁
      simp only [if_neg hp₂] at hc₂
      simp only [if_neg hpar]
      omega

theorem weighted_diameter_layer_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (f : V → ℕ)
    (hf : ∀ x, f x=0 → 2 ≤ ∑ y∈G.neighborFinset x, f y) :
    G.diam + 2 ≤ 2*(∑ v, f v) := by
  let : Nonempty V := hc.nonempty
  obtain ⟨x,y,hxy⟩ := G.exists_dist_eq_diam
  exact (weighted_profile_at G hc f hf x y hxy).1

theorem weighted_diameter_equality_layers (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (f : V → ℕ)
    (hf : ∀ x, f x=0 → 2 ≤ ∑ y∈G.neighborFinset x, f y)
    (x y : V) (hxy : G.dist x y=G.diam)
    (hd : 4≤G.diam) (hEq : G.diam+2=2*(∑ v, f v)) (i : ℕ) (hi : i≤G.diam) :
    (∑ v∈univ.filter (fun v => G.dist x v=i), f v) = if i%2=0 then 1 else 0 :=
  (weighted_profile_at G hc f hf x y hxy).2 hd hEq i hi

/-- The unit-weight consequence for any usual 2-dominating set. -/
theorem diameter_two_dom_layer_bound (G : SimpleGraph V) (hc : G.Connected)
    (S : Finset V) (hS : ∀ x ∉ S, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ G.Adj x u ∧ G.Adj x v) :
    G.diam + 2 ≤ 2*S.card := by
  classical
  let f (z : V) : ℕ := if z∈S then 1 else 0
  have h (x : V) (hx : f x=0) : 2 ≤ ∑ y∈G.neighborFinset x, f y := by
    have hm : x∉S := by simpa [f] using hx
    obtain ⟨u,hu,v,hv,huv,eu,ev⟩ := hS x hm
    have hsub : {u,v} ⊆ G.neighborFinset x := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact (G.mem_neighborFinset _ _).mpr eu
      · exact (G.mem_neighborFinset _ _).mpr ev
    have hh := sum_le_sum_of_subset (f:=f) hsub
    simpa [f,hu,hv,huv] using hh
  have H := weighted_diameter_layer_bound G hc f h
  have he : (∑ z, f z)=S.card := by
    simp [f]
  rwa [he] at H

/-- Conventional rainbow labels may give both colors to one vertex.
Only the total cardinalities matter for the distance-layer bound. -/
theorem set_rainbow_diameter_weight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (g : V → Finset Bool)
    (h : ∀ x, g x=∅ → ∀ c : Bool, ∃ y, G.Adj x y ∧ c∈g y) :
    G.diam+2 ≤ 2*(∑ z, (g z).card) := by
  classical
  apply weighted_diameter_layer_bound G hc
  intro x hx
  have he : g x=∅ := card_eq_zero.mp hx
  obtain ⟨u,eu,hu⟩ := h x he false
  obtain ⟨v,ev,hv⟩ := h x he true
  by_cases e : u=v
  · have hsize : 2≤(g u).card := by
      exact one_lt_card.mpr ⟨false,hu,true,e ▸ hv,Bool.false_ne_true⟩
    exact hsize.trans (single_le_sum (f:=fun a => (g a).card) (fun _ _ => Nat.zero_le _)
      ((G.mem_neighborFinset _ _).mpr eu))
  · have hsub : {u,v} ⊆ G.neighborFinset x := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact (G.mem_neighborFinset _ _).mpr eu
      · exact (G.mem_neighborFinset _ _).mpr ev
    have huc : 0<(g u).card := card_pos.mpr ⟨false,hu⟩
    have hvc : 0<(g v).card := card_pos.mpr ⟨true,hv⟩
    have hh := sum_le_sum_of_subset (f:=fun a => (g a).card) hsub
    simp [e] at hh
    omega

/-- Italian (Roman {2}) domination is the same neighbor requirement with
labels restricted to 0, 1, and 2. -/
noncomputable def italianNumber (G : SimpleGraph V) [DecidableRel G.Adj] :=
  sInf {n : ℕ | ∃ f : V → ℕ, (∀ x, f x≤2) ∧
    (∀ x, f x=0 → 2≤ ∑ y∈G.neighborFinset x,f y) ∧ (∑ v,f v)=n}

/-- Diameter bound stated directly on the Italian domination number. -/
theorem italian_diameter (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) :
    G.diam+2 ≤ 2*italianNumber G := by
  let A := {n : ℕ | ∃ f : V → ℕ, (∀ x, f x≤2) ∧
    (∀ x, f x=0 → 2≤ ∑ y∈G.neighborFinset x,f y) ∧ (∑ v,f v)=n}
  have hw : (∑ _ : V, 1) ∈ A := ⟨fun _ => 1,by simp,by simp,rfl⟩
  obtain ⟨f,_,hd,he⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change (∑ v, f v)=italianNumber G at he
  rw [← he]
  exact weighted_diameter_layer_bound G hc f hd

theorem normalized_285 (G : SimpleGraph V) (hc : G.Connected) :
    G.diam + 2 ≤ 2*rainbowNumber G := by
  have top : Rainbow G (fun _ => some false) := by simp [Rainbow]
  obtain ⟨f,hf,he⟩ := Nat.sInf_mem (s:={n | ∃ f : V → Option Bool,
    Rainbow G f ∧ (colors f).card=n}) ⟨_,_,top,rfl⟩
  have hd : ∀ x ∉ colors f, ∃ u∈colors f, ∃ v∈colors f,
      u≠v ∧ G.Adj x u ∧ G.Adj x v := by
    intro x hx
    have hz : f x=none := by simpa [colors] using hx
    obtain ⟨u,hu,eu⟩ := hf x hz false
    obtain ⟨v,hv,ev⟩ := hf x hz true
    refine ⟨u,by simp [colors,eu],v,by simp [colors,ev],?_,hu,hv⟩
    intro ee
    rw [ee,ev] at eu
    contradiction
  change (colors f).card=rainbowNumber G at he
  rw [← he]
  exact diameter_two_dom_layer_bound G hc (colors f) hd

theorem normalized_285_sharp (m : ℕ) :
    (pathGraph (2*m+1)).diam + 2 = 2*rainbowNumber (pathGraph (2*m+1)) := by
  let G := pathGraph (2*m+1)
  let a : Fin (2*m+1) := ⟨0,by omega⟩
  let b : Fin (2*m+1) := ⟨2*m,by omega⟩
  have hc : G.Connected := path_connected (by omega)
  have he : G.dist a b = 2*m := dist_forward a b (by change 0 ≤ 2*m; omega)
  have hd : G.dist a b ≤ G.diam := G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)
  have hu := normalized_285 G hc
  change G.diam+2=2*rainbowNumber G
  have hr : rainbowNumber G=m+1 := path_rainbowExact m
  omega

/-- The same odd paths attain the bound for Italian domination as well. -/
theorem italian_sharp_on_odd_paths (m : ℕ) :
    italianNumber (pathGraph (2*m+1))=m+1 := by
  classical
  let G := pathGraph (2*m+1)
  have hc : G.Connected := path_connected (by omega)
  let f (z : Fin (2*m+1)) : ℕ := if z∈colors (alt m) then 1 else 0
  have hw : (∑ z, f z)=m+1 := by simp [f,alt_size]
  have hcap (x) : f x ≤ 2 := by dsimp [f]; split <;> omega
  have hreq (x) (hx : f x=0) : 2≤∑ y∈G.neighborFinset x, f y := by
    have hz : alt m x=none := by simpa [f,colors] using hx
    obtain ⟨u,eu,hu⟩ := alt_valid m x hz false
    obtain ⟨v,ev,hv⟩ := alt_valid m x hz true
    have ne : u≠v := by intro e; rw [e,hv] at hu; contradiction
    have hsub : {u,v} ⊆ G.neighborFinset x := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact (G.mem_neighborFinset _ _).mpr eu
      · exact (G.mem_neighborFinset _ _).mpr ev
    have h := sum_le_sum_of_subset (f:=f) hsub
    simpa [f,colors,hu,hv,ne] using h
  have upper : italianNumber G≤m+1 :=
    Nat.sInf_le (show m+1∈{n : ℕ | ∃ k : Fin (2*m+1) → ℕ, (∀ x, k x≤2) ∧
        (∀ x, k x=0 → 2≤∑ y∈G.neighborFinset x,k y) ∧ (∑ z,k z)=n} from
      ⟨f,hcap,hreq,hw⟩)
  have low := italian_diameter G hc
  have hEq : G.diam+2=2*rainbowNumber G := normalized_285_sharp m
  have hR : rainbowNumber G=m+1 := path_rainbowExact m
  change italianNumber G=m+1
  omega

#print axioms normalized_285_sharp
#print axioms diameter_two_dom_layer_bound
#print axioms normalized_285
#print axioms weighted_diameter_layer_bound
#print axioms weighted_diameter_equality_layers
#print axioms set_rainbow_diameter_weight
#print axioms italian_diameter
#print axioms italian_sharp_on_odd_paths

/-- In an extremal graph of diameter at least four, even levels are individual
vertices of weight one. Every odd-layer vertex has weight zero and is adjacent
to the unique vertex on each of its neighboring even levels. -/
theorem weighted_diameter_equality_structure (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (f : V → ℕ)
    (hf : ∀ x, f x=0 → 2 ≤ ∑ y∈G.neighborFinset x, f y)
    (x y : V) (hxy : G.dist x y=G.diam)
    (hd : 4≤G.diam) (hEq : G.diam+2=2*(∑ v, f v)) :
    (∀ i≤G.diam, i%2=0 → ∃! v, G.dist x v=i) ∧
    (∀ v, (G.dist x v)%2=0 → f v=1) ∧
    (∀ v, (G.dist x v)%2=1 → f v=0 ∧
      (∀ w, G.dist x w+1=G.dist x v → G.Adj v w) ∧
      (∀ w, G.dist x w=G.dist x v+1 → G.Adj v w)) := by
  classical
  let : Nonempty V := ⟨x⟩
  let F (i : ℕ) := (univ : Finset V).filter fun z => G.dist x z=i
  let A (i : ℕ) := ∑ z∈F i, f z
  have xBound (z : V) : G.dist x z≤G.diam := G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)
  have he (i : ℕ) (hi : i≤G.diam) : A i=if i%2=0 then 1 else 0 :=
    weighted_diameter_equality_layers G hc f hf x y hxy hd hEq i hi
  have layer {i : ℕ} {v : V} (hv : G.dist x v=i) : v∈F i :=
    mem_filter.mpr ⟨mem_univ _,hv⟩
  have leMass {i : ℕ} {v : V} (hv : G.dist x v=i) : f v≤A i :=
    single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (layer hv)
  have oddZero (v : V) (hp : (G.dist x v)%2=1) : f v=0 := by
    have H := leMass (rfl : G.dist x v=G.dist x v)
    have h := he _ (xBound v)
    simp [hp] at h
    omega
  have positiveEven {v : V} (hp : f v≠0) : (G.dist x v)%2=0 := by
    by_contra h
    exact hp (oddZero v (by omega))
  let N (v : V) := (G.neighborFinset v).filter fun w => f w≠0
  have sameMass (v : V) : (∑ w∈N v, f w)=∑ w∈G.neighborFinset v, f w := by
    apply sum_subset (filter_subset _ _)
    intro w hw hn
    by_contra hh
    exact hn (mem_filter.mpr ⟨hw,hh⟩)
  have goodNeighbor {v w : V} (hw : w∈N v) :
      G.Adj v w ∧ (G.dist x w)%2=0 ∧ f w≠0 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
    exact ⟨(G.mem_neighborFinset v w).mp h₁,positiveEven h₂,h₂⟩
  have evenOne (v : V) (hp : (G.dist x v)%2=0) : f v=1 := by
    have mass : A (G.dist x v)=1 := by rw [he _ (xBound v),if_pos hp]
    have low := leMass (rfl : G.dist x v=G.dist x v)
    have hpos : f v≠0 := by
      intro hz
      have sub : N v ⊆ F (G.dist x v) := by
        intro w hw
        obtain ⟨e,hpe,_⟩ := goodNeighbor hw
        have ⟨b₁,b₂⟩ := adjacent_levels hc e (x:=x)
        exact layer (by omega)
      have hs : (∑ w∈N v, f w) ≤ A (G.dist x v) := sum_le_sum_of_subset sub
      rw [sameMass,mass] at hs
      exact (by have := hf v hz; omega : False)
    omega
  have uniqueEven (i : ℕ) (hi : i≤G.diam) (hp : i%2=0) : ∃! v, G.dist x v=i := by
    obtain ⟨v,hv⟩ := levels_exist hc (hxy.symm ▸ hi)
    refine ⟨v,hv,?_⟩
    intro w hw
    by_contra ne
    have hin : {w,v} ⊆ F i := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact layer hw
      · exact layer hv
    have a1 : f v=1 := evenOne v (by rw [hv,hp])
    have a2 : f w=1 := evenOne w (by rw [hw,hp])
    have hh : (∑ z∈({w,v}:Finset V),f z)≤A i := sum_le_sum_of_subset hin
    simp [ne,a1,a2,he i hi,hp] at hh
  refine ⟨uniqueEven,evenOne,?_⟩
  intro v hv
  have fz := oddZero v hv
  refine ⟨fz,?_,?_⟩
  · intro w hw
    by_contra hnot
    have sub : N v ⊆ F (G.dist x v+1) := by
      intro z hz
      obtain ⟨e,hpe,_⟩ := goodNeighbor hz
      have ⟨b₁,b₂⟩ := adjacent_levels hc e (x:=x)
      have heq : G.dist x z=G.dist x v+1 := by
        by_contra hn
        have hl : G.dist x z=G.dist x w := by omega
        have hi : G.dist x w%2=0 := by omega
        have hu := (uniqueEven (G.dist x w) (xBound w) hi).unique hl rfl
        exact hnot (hu ▸ e)
      exact layer heq
    have hsmall : A (G.dist x v+1)≤1 := by
      by_cases hh : G.dist x v+1≤G.diam
      · rw [he _ hh,if_pos (by omega)]
      · have hempty : F (G.dist x v+1)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          have e := (mem_filter.mp hz).2
          have := xBound z
          omega
        simp [A,hempty]
    have hs : (∑ z∈N v,f z)≤A (G.dist x v+1) := sum_le_sum_of_subset sub
    rw [sameMass] at hs
    have := hf v fz
    omega
  · intro w hw
    by_contra hnot
    have sub : N v ⊆ F (G.dist x v-1) := by
      intro z hz
      obtain ⟨e,hpe,_⟩ := goodNeighbor hz
      have ⟨b₁,b₂⟩ := adjacent_levels hc e (x:=x)
      have heq : G.dist x z=G.dist x v-1 := by
        by_contra hn
        have hl : G.dist x z=G.dist x w := by omega
        have hi : G.dist x w%2=0 := by omega
        have hu := (uniqueEven (G.dist x w) (xBound w) hi).unique hl rfl
        exact hnot (hu ▸ e)
      exact layer heq
    have hsmall : A (G.dist x v-1)≤1 := by
      rw [he _ (by have := xBound v; omega),if_pos (by omega)]
    have hs : (∑ z∈N v,f z)≤A (G.dist x v-1) := sum_le_sum_of_subset sub
    rw [sameMass] at hs
    have := hf v fz
    omega

#print axioms weighted_diameter_equality_structure

/-- The layer condition describes a chain of singleton even levels separated by
nonempty odd layers. All edges from an odd layer to either adjacent singleton
are present; edges inside odd layers are unrestricted. -/
def AlternatingLayers (G : SimpleGraph V) (x : V) : Prop :=
  G.diam%2=0 ∧
  (∀ i≤G.diam, i%2=0 → ∃! v, G.dist x v=i) ∧
  (∀ v, (G.dist x v)%2=1 →
    (∀ w, G.dist x w+1=G.dist x v → G.Adj v w) ∧
    (∀ w, G.dist x w=G.dist x v+1 → G.Adj v w))

theorem alternating_layers_construct_rainbow (G : SimpleGraph V) (hc : G.Connected)
    (x : V) (H : AlternatingLayers G x) :
    ∃ g : V → Option Bool, Rainbow G g ∧ G.diam+2=2*(colors g).card := by
  classical
  let : Nonempty V := ⟨x⟩
  obtain ⟨hpar,hu,ha⟩ := H
  let g (v : V) : Option Bool := if G.dist x v%2=0
    then some (decide (G.dist x v%4=0)) else none
  let E := (univ : Finset V).filter fun z => G.dist x z%2=0
  have xBound (z : V) : G.dist x z≤G.diam := G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)
  have he (v : V) : v∈E ↔ G.dist x v%2=0 := by simp [E]
  have support_eq : colors g = E := by
    ext v
    rw [he]
    simp only [colors,mem_filter,mem_univ,true_and,g]
    split <;> simp_all only [ne_eq,reduceCtorEq,not_false_eq_true,not_true_eq_false]
  have hg : Rainbow G g := by
    intro v hv c
    let j := G.dist x v
    have jodd : j%2=1 := by
      by_contra hn
      have h : j%2=0 := by omega
      simp [g,j,h] at hv
    have jmax : j≤G.diam := xBound v
    obtain ⟨a,ea,_⟩ := hu (j-1) (by omega) (by omega)
    obtain ⟨b,eb,_⟩ := hu (j+1) (by omega) (by omega)
    have adjA : G.Adj v a := (ha v jodd).1 a (by omega)
    have adjB : G.Adj v b := (ha v jodd).2 b eb
    have ae : G.dist x a%2=0 := by omega
    have be : G.dist x b%2=0 := by omega
    have opp : (G.dist x a%4=0) ↔ ¬ (G.dist x b%4=0) := by omega
    cases c <;> by_cases haa : G.dist x a%4=0
    · exact ⟨b,adjB,by simp [g,be,opp.mp haa]⟩
    · exact ⟨a,adjA,by simp [g,ae,haa]⟩
    · exact ⟨a,adjA,by simp [g,ae,haa]⟩
    · have hbb : G.dist x b%4=0 := by by_contra hh; exact haa (opp.mpr hh)
      exact ⟨b,adjB,by simp [g,be,hbb]⟩
  let r (z : E) : Fin (G.diam/2+1) := ⟨G.dist x z.val/2,by have := xBound z.val; omega⟩
  have rinj : Function.Injective r := by
    intro a b hab
    have e := congrArg Fin.val hab
    change G.dist x a.val/2=G.dist x b.val/2 at e
    have ea := (he a.val).mp a.2
    have eb := (he b.val).mp b.2
    have ee : G.dist x a.val=G.dist x b.val := by omega
    exact Subtype.ext ((hu _ (xBound b.val) eb).unique ee rfl)
  have rsurj : Function.Surjective r := by
    intro k
    have hk := k.isLt
    obtain ⟨z,hz,_⟩ := hu (2*k.val) (by omega) (by omega)
    refine ⟨⟨z,(he z).mpr (by omega)⟩, Fin.ext ?_⟩
    change G.dist x z/2=k.val
    omega
  have hcard := Fintype.card_of_bijective (f:=r) ⟨rinj,rsurj⟩
  rw [Fintype.card_coe,Fintype.card_fin] at hcard
  exact ⟨g,hg,by rw [support_eq,hcard]; omega⟩

/-- At diameter at least four, equality for Italian domination and equality
for singleton rainbow domination are equivalent to the same explicit shape
of the layers from either end of any fixed diametral pair. -/
theorem diameter_extremal_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x y : V) (hxy : G.dist x y=G.diam) (hd : 4≤G.diam) :
    (G.diam+2=2*italianNumber G ↔ AlternatingLayers G x) ∧
    (G.diam+2=2*rainbowNumber G ↔ AlternatingLayers G x) := by
  classical
  have it_of_set (g : V → Option Bool) (hg : Rainbow G g) :
      italianNumber G≤(colors g).card := by
    let f (z : V) : ℕ := if z∈colors g then 1 else 0
    have hw : (∑ z, f z)=(colors g).card := by simp [f]
    have hcap (v) : f v≤2 := by dsimp [f]; split <;> omega
    have hreq (v) (hv : f v=0) : 2≤∑ z∈G.neighborFinset v, f z := by
      have hnone : g v=none := by simpa [f,colors] using hv
      obtain ⟨a,ea,ha⟩ := hg v hnone false
      obtain ⟨b,eb,hb⟩ := hg v hnone true
      have ne : a≠b := by intro e; rw [e,hb] at ha; contradiction
      have sb : {a,b}⊆G.neighborFinset v := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact (G.mem_neighborFinset _ _).mpr ea
        · exact (G.mem_neighborFinset _ _).mpr eb
      have h := sum_le_sum_of_subset (f:=f) sb
      simpa [f,colors,ha,hb,ne] using h
    exact Nat.sInf_le (show (colors g).card ∈ {n : ℕ | ∃ f : V → ℕ, (∀ x, f x≤2) ∧
       (∀ x, f x=0 → 2≤ ∑ y∈G.neighborFinset x,f y) ∧ (∑ v,f v)=n}
       from ⟨f,hcap,hreq,hw⟩)
  have it_to_shape (eq : G.diam+2=2*italianNumber G) : AlternatingLayers G x := by
    let A := {n : ℕ | ∃ f : V → ℕ, (∀ v, f v≤2) ∧
       (∀ v, f v=0 → 2≤∑ w∈G.neighborFinset v,f w) ∧ (∑ v,f v)=n}
    have hw : (∑ _ : V,1) ∈ A := ⟨fun _ => 1,by simp,by simp,rfl⟩
    obtain ⟨f,_,hdF,he⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
    change (∑ v,f v)=italianNumber G at he
    have heq : G.diam+2=2*(∑ v,f v) := by rw [he]; exact eq
    obtain ⟨hu,_,ha⟩ := weighted_diameter_equality_structure G hc f hdF x y hxy hd heq
    exact ⟨by omega,hu,fun v hv => (ha v hv).2⟩
  refine ⟨⟨it_to_shape,?_⟩,⟨?_,?_⟩⟩
  · intro hs
    obtain ⟨g,hg,he⟩ := alternating_layers_construct_rainbow G hc x hs
    have h := it_of_set g hg
    have l := italian_diameter G hc
    omega
  · intro eq
    have top : Rainbow G (fun _ => some false) := by simp [Rainbow]
    obtain ⟨g,hg,he⟩ := Nat.sInf_mem (s:={n : ℕ | ∃ f : V → Option Bool,
      Rainbow G f ∧ (colors f).card=n}) ⟨_,_,top,rfl⟩
    change (colors g).card=rainbowNumber G at he
    have h := it_of_set g hg
    rw [he] at h
    have l := italian_diameter G hc
    exact it_to_shape (by omega)
  · intro hs
    obtain ⟨g,hg,he⟩ := alternating_layers_construct_rainbow G hc x hs
    have h : rainbowNumber G≤(colors g).card := Nat.sInf_le (s:={n : ℕ |
      ∃ f : V → Option Bool,Rainbow G f ∧ (colors f).card=n}) ⟨g,hg,rfl⟩
    have l := normalized_285 G hc
    omega

#print axioms alternating_layers_construct_rainbow
#print axioms diameter_extremal_iff
end PathRainbow
