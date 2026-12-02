import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.BigOperators.Ring.Finset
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

end PathRainbow
