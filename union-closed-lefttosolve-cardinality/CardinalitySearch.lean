import CardinalitySeven
import Mathlib.Data.Finset.Order

namespace UnionClosedBoundary.Search

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A partial assignment agrees with its completion at every fixed coordinate. -/
def Agrees (p : I → Option Bool) (b : I → Bool) : Prop :=
  ∀ i v, p i = some v → b i = v

def value (w : ℤ) (b : Bool) : ℤ := if b then w else 0

def lower (w : ℤ) (p : Option Bool) : ℤ :=
  match p with
  | some b => value w b
  | none => min w 0

def lowerRow (row : I → ℤ) (p : I → Option Bool) : ℤ :=
  ∑ i, lower (row i) (p i)

def actualRow (row : I → ℤ) (b : I → Bool) : ℤ :=
  ∑ i, value (row i) (b i)

omit [DecidableEq I] in
theorem lower_valid (row : I → ℤ) (p : I → Option Bool) (b : I → Bool)
    (agree : Agrees p b) : lowerRow row p ≤ actualRow row b := by
  unfold lowerRow actualRow
  apply sum_le_sum
  intro i _
  cases hp : p i with
  | none =>
    cases b i
    · simp [lower,value]
    · simp [lower,value]
  | some v => simp [lower,agree i v hp]

/-- Fixing a coordinate adds exactly its local contribution to the lower bound. -/
theorem lower_update (row : I → ℤ) (p : I → Option Bool) (i : I) (v : Bool) :
    lowerRow row (Function.update p i (some v)) =
      lowerRow row p - lower (row i) (p i) + value (row i) v := by
  classical
  unfold lowerRow
  have eq : ∑ j ∈ (univ : Finset I).erase i, lower (row j) (Function.update p i (some v) j) =
      ∑ j ∈ (univ : Finset I).erase i, lower (row j) (p j) := by
    apply sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (ne_of_mem_erase hj)]
  have hl := sum_erase_add (s := (univ : Finset I))
    (fun j => lower (row j) (Function.update p i (some v) j)) (mem_univ i)
  have hr := sum_erase_add (s := (univ : Finset I)) (fun j => lower (row j) (p j)) (mem_univ i)
  rw [eq] at hl
  simp only [Function.update_self] at hl
  rw [← hl,← hr]
  change _ + value (row i) v = _
  omega

omit [Fintype I] in
theorem agrees_update (p : I → Option Bool) (b : I → Bool) (i : I) (agree : Agrees p b) :
    Agrees (Function.update p i (some (b i))) b := by
  intro j v hj
  by_cases eq : j = i
  · subst j
    simpa using hj
  · exact agree j v (by simpa [Function.update_of_ne eq] using hj)

/-- If one fixing violates a certified row lower bound, every completion satisfying
the row takes the other branch. -/
theorem row_forces (row : I → ℤ) (p : I → Option Bool) (b : I → Bool)
    (agree : Agrees p b) (limit : ℤ) (bound : actualRow row b ≤ limit)
    (i : I) (v : Bool)
    (tooHigh : limit < lowerRow row (Function.update p i (some v))) : b i = !v := by
  by_cases hv : b i = v
  · have hb := lower_valid row _ b (agrees_update p b i agree)
    rw [hv] at hb
    omega
  · cases hv' : b i <;> cases v <;> simp_all

/-- Ordered masks are compared with false before true. -/
def LexLE (b c : I → Bool) : List I → Prop
  | [] => True
  | i :: is => b i = false ∧ c i = true ∨ b i = c i ∧ LexLE b c is

omit [Fintype I] [DecidableEq I] in
theorem lex_cons_of_equal (b c : I → Bool) {i : I} {is : List I}
    (heq : b i = c i) : LexLE b c (i :: is) ↔ LexLE b c is := by
  rw [LexLE]
  simp [← heq]

omit [Fintype I] [DecidableEq I] in
theorem lex_head (b c : I → Bool) {i : I} {is : List I}
    (h : LexLE b c (i :: is)) : b i = true → c i = true := by
  intro hi
  rcases h with hh | hh
  · exact (Bool.noConfusion (hi.symm.trans hh.1))
  · exact hh.1.symm.trans hi

#print axioms row_forces
#print axioms lex_head


def lexCode (b : I → Bool) : List I → ℕ
  | [] => 0
  | i :: is => (if b i then 2 ^ is.length else 0) + lexCode b is

omit [Fintype I] [DecidableEq I] in
theorem lexCode_lt (b : I → Bool) (is : List I) : lexCode b is < 2 ^ is.length := by
  induction is with
  | nil => simp [lexCode]
  | cons i is ih =>
    simp only [lexCode,List.length_cons,pow_succ]
    cases b i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

omit [Fintype I] [DecidableEq I] in
theorem lexLE_iff (b c : I → Bool) (is : List I) :
    LexLE b c is ↔ lexCode b is ≤ lexCode c is := by
  induction is with
  | nil => simp [LexLE,lexCode]
  | cons i is ih =>
    have hb := lexCode_lt b is
    have hc := lexCode_lt c is
    rw [LexLE,lexCode,lexCode,ih]
    cases b i <;> cases c i <;> simp <;> omega

omit [Fintype I] [DecidableEq I] in
/-- Choose a lexicographically least satisfying vector. Any prescribed
transformation preserving feasibility cannot decrease this vector. -/
theorem exists_lex_min [Fintype (I → Bool)] (is : List I)
    (good : (I → Bool) → Prop) (hs : ∃ b, good b) :
    ∃ b, good b ∧ ∀ c, good c → LexLE b c is := by
  classical
  let S := (univ : Finset (I → Bool)).filter good
  have hn : S.Nonempty := by
    obtain ⟨b,hb⟩ := hs
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  obtain ⟨b,hb,hmin⟩ := S.exists_min_image (fun x => lexCode x is) hn
  exact ⟨b,(mem_filter.mp hb).2,fun c hc =>
    (lexLE_iff b c is).2 (hmin c (mem_filter.mpr ⟨mem_univ _,hc⟩))⟩

#print axioms exists_lex_min


omit [Fintype I] [DecidableEq I] in
theorem lex_drop_prefix (b c : I → Bool) (pre tail : List I)
    (agree : ∀ i ∈ pre, b i = c i) :
    LexLE b c (pre ++ tail) ↔ LexLE b c tail := by
  induction pre with
  | nil => rfl
  | cons i pre ih =>
    rw [List.cons_append,lex_cons_of_equal b c (agree i (by simp))]
    exact ih (fun j hj => agree j (by simp [hj]))

omit [Fintype I] [DecidableEq I] in
theorem lex_forces (b : I → Bool) (π : I → I)
    (pre tail : List I) (i : I) (h : LexLE b (b ∘ π) (pre ++ i :: tail))
    (agree : ∀ j ∈ pre, b j = b (π j)) :
    (b i = true → b (π i) = true) ∧ (b (π i) = false → b i = false) := by
  have hh := (lex_drop_prefix b (b ∘ π) pre (i :: tail) agree).1 h
  have h1 := lex_head b (b ∘ π) hh
  refine ⟨h1, ?_⟩
  intro hb
  cases hv : b i
  · rfl
  · have hx : b (π i) = true := h1 hv
    rw [hx] at hb
    exact hb

#print axioms lex_forces

end UnionClosedBoundary.Search
