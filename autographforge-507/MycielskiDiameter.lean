import MycielskiRows

namespace MycielskiDiameter
open SimpleGraph MycielskiGrowth MycielskiRows
open scoped ENat
variable {V : Type*}

def Close (G : SimpleGraph V) (x y : V) : Prop :=
  x=y ∨ G.Adj x y ∨ ∃ z,G.Adj x z ∧ G.Adj z y

theorem Close.symm {G : SimpleGraph V} {x y : V} (h : Close G x y) : Close G y x := by
  rcases h with e|e|⟨z,e,f⟩
  · exact Or.inl e.symm
  · exact Or.inr (Or.inl e.symm)
  · exact Or.inr (Or.inr ⟨z,f.symm,e.symm⟩)

theorem close_lift {G : SimpleGraph V} (ni : ∀ x,∃ y,G.Adj x y)
    (h : ∀ x y,Close G x y) (x y : Vert V) : Close (Lift G) x y := by
  have oldold (a b : V) : Close (Lift G) (old a) (old b) := by
    rcases h a b with rfl|e|⟨z,e,f⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨old z,e,f⟩)
  have oldshadow (a b : V) : Close (Lift G) (old a) (shadow b) := by
    rcases h a b with rfl|e|⟨z,e,f⟩
    · obtain ⟨z,e⟩ := ni a
      exact Or.inr (Or.inr ⟨old z,e,e.symm⟩)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨old z,e,f⟩)
  have oldapex (a : V) : Close (Lift G) (old a) apex := by
    obtain ⟨z,e⟩ := ni a
    exact Or.inr (Or.inr ⟨shadow z,e,True.intro⟩)
  rcases x with (a|(a|a)) <;> rcases y with (b|(b|b))
  · exact oldold a b
  · exact oldshadow a b
  · cases b; exact oldapex a
  · exact (oldshadow b a).symm
  · exact Or.inr (Or.inr ⟨apex,True.intro,True.intro⟩)
  · cases b; exact Or.inr (Or.inl True.intro)
  · cases a; exact (oldapex b).symm
  · cases a; exact Or.inr (Or.inl True.intro)
  · cases a; cases b; exact Or.inl rfl

theorem family_close (n : ℕ) (x y : Vertices n) : Close (family n) x y := by
  induction n with
  | zero =>
    by_cases h : x=y
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | succ n ih =>
    exact close_lift (family_no_isolates n) ih x y

theorem edist_le_two {G : SimpleGraph V} {u v : V} (h : Close G u v) : G.edist u v≤2 := by
  rcases h with rfl|e|⟨z,e,f⟩
  · simp
  · rw [G.edist_eq_one_iff_adj.mpr e]
    decide
  · calc
      _ ≤ G.edist u z+G.edist z v := G.edist_triangle
      _ ≤ 2 := by rw [G.edist_eq_one_iff_adj.mpr e,G.edist_eq_one_iff_adj.mpr f]; decide

theorem family_diameter (n : ℕ) : (family (n+1)).ediam=2 := by
  apply le_antisymm (ediam_le_of_edist_le (fun u v=>edist_le_two (family_close _ u v)))
  obtain ⟨v⟩ := vertsNonempty n
  let G := family n
  change 2 ≤ (Lift G).ediam
  have h : ¬(Lift G).edist (old v) apex ≤ 1 := by
    rw [edist_le_one_iff_adj_or_eq]
    rintro (e|e)
    · exact e
    · simp [old,apex] at e
  have p := not_lt.mp (fun t=>h (ENat.lt_two_iff.mp t))
  exact p.trans edist_le_ediam

theorem normalized_463_refuted :
    (family 2).Connected ∧ TriangleFree (family 2) ∧ (family 2).cliqueNum=2 ∧
    (family 2).chromaticNumber=4 ∧ (family 2).ediam=2 :=
  ⟨family_connected 2,family_trianglefree 2,family_clique 2,
    three_rows_counterexample.2.2.2.2.2.1,family_diameter 1⟩

#print axioms family_diameter
#print axioms normalized_463_refuted
end MycielskiDiameter
