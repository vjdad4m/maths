import OMAStatements.S_mo_372033
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Field.Rat

open OMA.S_mo_372033

private inductive D where
  | bot | a | b | c | d | e | top
deriving DecidableEq

private instance : Fintype D where
  elems := {.bot, .a, .b, .c, .d, .e, .top}
  complete x := by cases x <;> decide

private def below (s t : D) : Prop := s = .bot ∨ s = t ∨ t = .top

private instance (s t : D) : Decidable (below s t) := by
  unfold below
  infer_instance

private def meet (s t : D) : D :=
  if below s t then s else if below t s then t else .bot

private def join (s t : D) : D :=
  if below s t then t else if below t s then s else .top

private instance : Lattice D where
  le := below
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf := meet
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  sup := join
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide

private instance : DecidableLE D := fun s t => inferInstanceAs (Decidable (below s t))

private instance : BoundedOrder D where
  top := .top
  le_top := by decide
  bot := .bot
  bot_le := by decide



private def boundaryMult (t : D) : ℕ :=
  if ¬ D.a ≤ t ∧ ∀ u : D, t ≤ u → t ≠ u → D.a ≤ u then 1 else 0

private def topIdx (v : D) : Idx topMult v :=
  ⟨⟨⊤, le_top⟩, ⟨0, by simp [topMult]⟩⟩

private def firstArrow (K : Type) [Field K] : Arrow K topMult boundaryMult where
  atV v := {
    toFun := fun z _ => z (topIdx v)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  commutes _ _ := rfl


private instance idxFinite (m : D → ℕ) (v : D) : Fintype (Idx m v) :=
  inferInstanceAs (Fintype ((t : {t : D // v ≤ t}) × Fin (m t.1)))

private instance idxEq (m : D → ℕ) (v : D) : DecidableEq (Idx m v) :=
  inferInstanceAs (DecidableEq ((t : {t : D // v ≤ t}) × Fin (m t.1)))

/-- Five atoms above a common bottom, below a common top: the first
injective has dimension seven and the next consists of four two-dimensional
injectives. This refutes only the monotonicity question, not Frankl's conjecture. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372033.main) := by
  intro mono
  have uniqueTop : ∀ (v : D) (k : Idx topMult v), k = topIdx v := by decide
  have inhabited : ∀ (v : D), (∃ _ : Idx boundaryMult v, True) ↔ ¬ D.a ≤ v := by decide
  have sole : ∀ (v : D) (j k : Idx boundaryMult v), j.1.1 = v → k = j := by decide
  let d := firstArrow ℚ
  have hk : ∀ (v : D) (a : Idx topMult v → ℚ), d.atV v a = 0 ↔ D.a ≤ v ∨ a = 0 := by
    intro v a
    constructor
    · intro h
      by_cases hv : D.a ≤ v
      · exact Or.inl hv
      · obtain ⟨j, _⟩ := (inhabited v).2 hv
        right
        ext i
        rw [uniqueTop v i]
        exact congrFun h j
    · rintro (hv | rfl)
      · funext j
        exact ((inhabited v).1 ⟨j, trivial⟩ hv).elim
      · rfl
  have hs : hitsSocle d := by
    intro v z hz
    by_cases h : ∃ j : Idx boundaryMult v, j.1.1 = v
    · obtain ⟨j, hj⟩ := h
      refine ⟨fun _ => z j, ?_⟩
      funext k
      rw [sole v j k hj]
      rfl
    · refine ⟨0, ?_⟩
      funext k
      exact (hz k (fun he => h ⟨k, he⟩)).symm
  have h := mono ℚ D D.a (by decide) (by decide) d (.start d hk hs)
  have h₀ : totalDim (@topMult D _ _ _) = 7 := by decide
  have h₁ : totalDim boundaryMult = 8 := by decide
  rw [h₀, h₁] at h
  exact (by decide : ¬ 8 ≤ 7) h
