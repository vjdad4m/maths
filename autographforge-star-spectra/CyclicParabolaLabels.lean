import CyclicParabola

namespace LapComplement

def PositiveSupports {n : ℕ} (a b : Fin n) : Prop :=
  ∀ c : Fin n, lineDet (paraPoint a.val) (paraPoint b.val) (paraPoint c.val)≥0 ∧
    (c≠a → c≠b → 0<lineDet (paraPoint a.val) (paraPoint b.val) (paraPoint c.val))

def NegativeSupports {n : ℕ} (a b : Fin n) : Prop :=
  ∀ c : Fin n, lineDet (paraPoint a.val) (paraPoint b.val) (paraPoint c.val)≤0 ∧
    (c≠a → c≠b → lineDet (paraPoint a.val) (paraPoint b.val) (paraPoint c.val)<0)

theorem para_consecutive_support {n : ℕ} {a b : Fin n} (q : a.val+1=b.val) :
    PositiveSupports a b := by
  intro c
  have strict (ca : c≠a) (cb : c≠b) :
      0<lineDet (paraPoint a.val) (paraPoint b.val) (paraPoint c.val) := by
    rw [←q]
    apply para_adjacent_strict a.val c.val (fun q=>ca (Fin.ext q))
    exact fun r=>cb (Fin.ext (r.trans q))
  refine ⟨?_,strict⟩
  by_cases ca : c=a
  · subst c
    rw [para_det_zero_left]
  · by_cases cb : c=b
    · subst c
      rw [para_det_zero_right]
    · exact (strict ca cb).le

theorem para_endpoints_support {n : ℕ} {a b : Fin n} (q : a.val=0) (e : b.val+1=n) :
    NegativeSupports a b := by
  intro c
  have strict (ca : c≠a) (cb : c≠b) :
      lineDet (paraPoint a.val) (paraPoint b.val) (paraPoint c.val)<0 := by
    have cl := c.isLt
    have ne1 : c.val≠a.val := fun d=>ca (Fin.ext d)
    have ne2 : c.val≠b.val := fun d=>cb (Fin.ext d)
    exact para_endpoint_strict a.val b.val c.val (by omega) (by omega)
  refine ⟨?_,strict⟩
  by_cases ca : c=a
  · subst c
    rw [para_det_zero_left]
  · by_cases cb : c=b
    · subst c
      rw [para_det_zero_right]
    · exact (strict ca cb).le

theorem para_support_reverse_pos {n : ℕ} {a b : Fin n} (h : PositiveSupports a b) :
    NegativeSupports b a := by
  intro c
  rw [lineDet_swap]
  exact ⟨neg_nonpos.mpr (h c).1,fun cb ca=>neg_neg_of_pos ((h c).2 ca cb)⟩

theorem para_support_reverse_neg {n : ℕ} {a b : Fin n} (h : NegativeSupports a b) :
    PositiveSupports b a := by
  intro c
  rw [lineDet_swap]
  exact ⟨neg_nonneg.mpr (h c).1,fun cb ca=>neg_pos_of_neg ((h c).2 ca cb)⟩

theorem cyclic_para_support {n : ℕ} {a b : Fin n} (h : cyclicAdj a b) :
    PositiveSupports a b ∨ NegativeSupports a b := by
  rcases h with q|q|⟨q,e⟩|⟨q,e⟩
  · exact Or.inl (para_consecutive_support q)
  · exact Or.inr (para_support_reverse_pos (para_consecutive_support q))
  · exact Or.inr (para_endpoints_support q e)
  · exact Or.inl (para_support_reverse_neg (para_endpoints_support q e))

#print axioms cyclic_para_support
end LapComplement
