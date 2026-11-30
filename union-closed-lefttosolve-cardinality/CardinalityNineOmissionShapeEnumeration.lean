import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

/-- Enumerate sorted core/leaf compositions of the remaining ambient slots. -/
def omissionShapeChoices : ℕ → ℕ → ℕ → List OmissionShape
  | 0, rem, _ => if rem=0 then [[]] else []
  | fuel+1, rem, lo =>
    if rem=0 then [[]] else
    (((List.range (rem+1)).filter fun c => 0<c).flatMap fun c =>
      (((List.range (rem-c+1)).filter fun l => lo≤shapeCode (c,l)).flatMap fun l =>
        (omissionShapeChoices fuel (rem-c-l) (shapeCode (c,l))).map fun s => (c,l)::s))

theorem shapeSize_cons (a : ℕ × ℕ) (s : OmissionShape) :
    shapeSize (a::s) = a.1+a.2+shapeSize s := rfl

theorem shapeSize_ge_length (s : OmissionShape) (h : ∀ a ∈ s, 1≤a.1) :
    s.length ≤ shapeSize s := by
  induction s with
  | nil => decide
  | cons a s ih =>
    have u := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have v := h a List.mem_cons_self
    rw [shapeSize_cons,List.length_cons]
    omega

theorem omissionShapeChoices_complete (s : OmissionShape) (fuel rem lo : ℕ)
    (hs : shapeSize s = rem) (hFuel : s.length ≤ fuel)
    (hpos : ∀ p ∈ s, 1 ≤ p.1)
    (order : s.Pairwise (fun a b => shapeCode a ≤ shapeCode b))
    (lower : ∀ p ∈ s, lo≤shapeCode p) :
    s ∈ omissionShapeChoices fuel rem lo := by
  induction s generalizing fuel rem lo with
  | nil =>
    have e : rem=0 := hs.symm
    cases fuel <;> simp [omissionShapeChoices,e]
  | cons p s ih =>
    obtain ⟨c,l⟩ := p
    have hc := hpos (c,l) List.mem_cons_self
    rw [shapeSize_cons] at hs
    change c+l+shapeSize s=rem at hs
    have rn : rem≠0 := by omega
    have low := lower (c,l) List.mem_cons_self
    have pw := List.pairwise_cons.mp order
    cases fuel with
    | zero => simp at hFuel
    | succ k =>
      have t : s ∈ omissionShapeChoices k (rem-c-l) (shapeCode (c,l)) := ih _ _ _
        (by omega) (by simp at hFuel; exact hFuel)
        (fun q hq => hpos _ (List.mem_cons_of_mem _ hq)) pw.2 pw.1
      simp only [omissionShapeChoices,if_neg rn]
      apply List.mem_flatMap.mpr
      refine ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩,?_⟩
      exact List.mem_flatMap.mpr ⟨l,List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega),decide_eq_true low⟩,List.mem_map.mpr ⟨s,t,rfl⟩⟩

def omissionShapeBoards : List OmissionShape :=
  (omissionShapeChoices 9 9 0).filter (fun s => 2≤(s.filter (fun a => a.1==1)).length)

theorem omissionShapeBoards_complete (s : OmissionShape) (sz : shapeSize s=9)
    (hpos : ∀ p∈s, 1≤p.1) (ord : s.Pairwise (fun a b => shapeCode a≤shapeCode b))
    (two : 2 ≤ (s.filter (fun a => a.1==1)).length) :
    s ∈ omissionShapeBoards := by
  have fuel := (shapeSize_ge_length s hpos).trans_eq sz
  exact List.mem_filter.mpr ⟨omissionShapeChoices_complete s 9 9 0 sz fuel hpos ord (by simp),
    decide_eq_true two⟩

#print axioms omissionShapeBoards_complete
end UnionClosedBoundary.NineMask
