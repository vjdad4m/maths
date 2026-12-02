import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Sum

/-! Known graph construction, checked directly against Mathlib's chromatic number. -/
namespace MycielskiGrowth
open Finset SimpleGraph
open scoped ENat

variable {V : Type*}

abbrev Vert (V : Type*) := V ⊕ (V ⊕ Unit)
def old (x : V) : Vert V := .inl x
def shadow (x : V) : Vert V := .inr (.inl x)
def apex : Vert V := .inr (.inr ())

def Lift (G : SimpleGraph V) : SimpleGraph (Vert V) where
  Adj a b := match a,b with
    | .inl x,.inl y => G.Adj x y
    | .inl x,.inr (.inl y) => G.Adj x y
    | .inr (.inl x),.inl y => G.Adj x y
    | .inr (.inl _),.inr (.inr _) => True
    | .inr (.inr _),.inr (.inl _) => True
    | _,_ => False
  symm := ⟨by
    rintro (a|(a|a)) (b|(b|b)) h
    all_goals first
      | (change G.Adj a b at h; change G.Adj b a; exact h.symm)
      | exact h⟩
  loopless := ⟨by
    rintro (a|(a|a)) h
    · exact G.loopless.irrefl a h
    · exact h
    · exact h⟩

def TriangleFree (G : SimpleGraph V) : Prop :=
  ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z

theorem lift_trianglefree {G : SimpleGraph V} (h : TriangleFree G) : TriangleFree (Lift G) := by
  rintro (a|(a|a)) (b|(b|b)) (c|(c|c)) p q r
  all_goals first
    | exact h a b c p q r
    | exact p
    | exact q
    | exact r

theorem lift_colorable_iff {G : SimpleGraph V} (k : ℕ) :
    (Lift G).Colorable (k+1) ↔ G.Colorable k := by
  constructor
  · rintro ⟨C⟩
    let bad := C apex
    let pick (v : V) := if C (old v)=bad then C (shadow v) else C (old v)
    have noBad (v : V) : pick v≠bad := by
      by_cases h : C (old v)=bad
      · simpa [pick,h,bad] using C.valid (show (Lift G).Adj (shadow v) apex from trivial)
      · simp [pick,h]
    have prop {u v : V} (e : G.Adj u v) : pick u≠pick v := by
      have oo := C.valid (show (Lift G).Adj (old u) (old v) from e)
      have so := C.valid (show (Lift G).Adj (shadow u) (old v) from e)
      have os := C.valid (show (Lift G).Adj (old u) (shadow v) from e)
      by_cases hu : C (old u)=bad <;> by_cases hv : C (old v)=bad
      · exact False.elim (oo (hu.trans hv.symm))
      · simpa [pick,hu,hv] using so
      · simpa [pick,hu,hv] using os
      · simpa [pick,hu,hv] using oo
    let R : G.Coloring {i : Fin (k+1) // i≠bad} :=
      Coloring.mk (fun v=>⟨pick v,noBad v⟩) (fun e h=>prop e (congrArg Subtype.val h))
    have co : Fintype.card {i : Fin (k+1) // i≠bad}=k := by
      rw [Fintype.card_subtype_compl (fun i : Fin (k+1)=>i=bad)]
      simp
    rw [←co]
    exact R.colorable
  · rintro ⟨C⟩
    let pick : Vert V → Fin (k+1)
      | .inl v => (C v).castSucc
      | .inr (.inl v) => (C v).castSucc
      | .inr (.inr _) => Fin.last k
    refine ⟨Coloring.mk pick ?_⟩
    rintro (a|(a|a)) (b|(b|b)) e
    all_goals first
      | exact fun h => C.valid e (Fin.castSucc_injective _ h)
      | exact False.elim e
      | exact Fin.castSucc_ne_last (C a)
      | exact (Fin.castSucc_ne_last (C b)).symm

theorem lift_chromatic [Finite V] (G : SimpleGraph V) :
    (Lift G).chromaticNumber=G.chromaticNumber+1 := by
  let k := G.chromaticNumber.toNat
  have hn : G.chromaticNumber ≠ ⊤ := G.chromaticNumber_ne_top_iff_exists.mpr
    ⟨_,G.colorable_chromaticNumber_of_fintype⟩
  have hk : (k : ℕ∞)=G.chromaticNumber := ENat.natCast_toNat hn
  rw [←hk]
  apply chromaticNumber_eq_iff_colorable_not_colorable.mpr
  refine ⟨(lift_colorable_iff k).mpr G.colorable_chromaticNumber_of_fintype,?_⟩
  cases h : k with
  | zero =>
    exact fun col=>(colorable_zero_iff.mp col).false apex
  | succ j =>
    intro col
    have low := ((lift_colorable_iff j).mp col).chromaticNumber_le
    rw [←hk,h] at low
    have contra : ¬((j+1:ℕ) : ℕ∞)≤j := by exact_mod_cast (show ¬j+1≤j by omega)
    exact contra low

theorem lift_no_isolates {G : SimpleGraph V} [Nonempty V] (h : ∀ v,∃ w,G.Adj v w) :
    ∀ v,∃ w,(Lift G).Adj v w := by
  rintro (v|(v|v))
  · obtain ⟨w,e⟩ := h v
    exact ⟨shadow w,e⟩
  · exact ⟨apex,trivial⟩
  · obtain ⟨a⟩ := ‹Nonempty V›
    exact ⟨shadow a,trivial⟩

theorem lift_apex_radius {G : SimpleGraph V} (h : ∀ v,∃ w,G.Adj v w) :
    ∀ v,(Lift G).edist v apex≤2 := by
  rintro (v|(v|v))
  · obtain ⟨w,e⟩ := h v
    have f : (Lift G).Adj (shadow w) apex := trivial
    have e' : (Lift G).Adj (old v) (shadow w) := e
    calc
      _ ≤ (Lift G).edist (old v) (shadow w)+(Lift G).edist (shadow w) apex :=
        (Lift G).edist_triangle
      _ ≤ 2 := by rw [(Lift G).edist_eq_one_iff_adj.mpr e',(Lift G).edist_eq_one_iff_adj.mpr f]; decide
  · have e : (Lift G).Adj (shadow v) apex := trivial
    change (Lift G).edist (shadow v) apex≤2
    rw [(Lift G).edist_eq_one_iff_adj.mpr e]
    decide
  · cases v
    exact (show (Lift G).edist (apex : Vert V) apex≤2 by simp)

theorem lift_connected {G : SimpleGraph V} (h : ∀ v,∃ w,G.Adj v w) : (Lift G).Connected := by
  have H (v : Vert V) : (Lift G).Reachable v apex := by
    rcases v with v|(v|v)
    · obtain ⟨w,e⟩ := h v
      exact (show (Lift G).Adj (old v) (shadow w) from e).reachable.trans
        (show (Lift G).Adj (shadow w) apex from trivial).reachable
    · exact (show (Lift G).Adj (shadow v) apex from trivial).reachable
    · cases v
      exact .rfl
  have : Nonempty (Vert V) := ⟨apex⟩
  exact ⟨fun u v=>(H u).trans (H v).symm⟩

def Vertices : ℕ → Type
  | 0 => Bool
  | n+1 => Vert (Vertices n)

instance vertsFinite (n : ℕ) : Fintype (Vertices n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ n ih => exact inferInstanceAs (Fintype (Vert (Vertices n)))

instance vertsNonempty (n : ℕ) : Nonempty (Vertices n) := by
  cases n
  · exact ⟨false⟩
  · exact ⟨apex⟩

def family : (n : ℕ) → SimpleGraph (Vertices n)
  | 0 => ⊤
  | n+1 => Lift (family n)

theorem family_trianglefree (n : ℕ) : TriangleFree (family n) := by
  induction n with
  | zero =>
    intro a b c ab ac bc
    change a≠b at ab
    change a≠c at ac
    change b≠c at bc
    cases a <;> cases b <;> cases c <;> (first | exact ab rfl | exact ac rfl | exact bc rfl)
  | succ n ih => exact lift_trianglefree ih

theorem family_no_isolates (n : ℕ) : ∀ v,∃ w,(family n).Adj v w := by
  induction n with
  | zero =>
    intro v
    change Bool at v
    exact ⟨!v,by change v≠ !v; cases v <;> decide⟩
  | succ n ih => exact lift_no_isolates ih

theorem family_connected (n : ℕ) : (family n).Connected := by
  cases n with
  | zero => exact connected_top
  | succ n => exact lift_connected (family_no_isolates n)

theorem family_chromatic (n : ℕ) : (family n).chromaticNumber=(n:ℕ∞)+2 := by
  induction n with
  | zero =>
    change (⊤ : SimpleGraph Bool).chromaticNumber=(0:ℕ∞)+2
    simp [chromaticNumber_top]
  | succ n ih =>
    change (Lift (family n)).chromaticNumber=_
    rw [lift_chromatic,ih]
    simp [Nat.cast_succ,add_assoc,add_left_comm,add_comm]

theorem family_has_edge (n : ℕ) : ∃ a b,(family n).Adj a b := by
  have ⟨a⟩ := vertsNonempty n
  obtain ⟨b,e⟩ := family_no_isolates n a
  exact ⟨a,b,e⟩

theorem family_order (n : ℕ) : Fintype.card (Vertices n)+1=3*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Vert (Vertices n))+1=3*2^(n+1)
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit,pow_succ]
    omega

#print axioms lift_colorable_iff
#print axioms lift_chromatic
#print axioms family_chromatic
#print axioms family_trianglefree
#print axioms family_order
end MycielskiGrowth
