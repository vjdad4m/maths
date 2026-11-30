import CardinalityNineOmissionShapeScores

namespace UnionClosedBoundary.NineMask

structure ShapeCheckData where
  pair : ℕ → ℕ → ℕ
  six : ℕ → ℕ → ℕ → ℕ
  five : ℕ → ℕ → ℕ → ℕ → ℕ

def shapeCheckPairs (s : OmissionShape) (w : ShapeCheckData) : Prop :=
  ∀ a ∈ shapeStock s 7, ∀ b ∈ shapeStock s 7, a<b →
    shapeWin s (a::b::shapeHigh s) (w.pair a b) ∨
    ∀ c ∈ shapeStock s 6,
      shapeWin s (c::a::b::shapeHigh s) (w.six a b c) ∨
      ∀ d ∈ shapeStock s 5, shapeWin s (d::c::a::b::shapeHigh s) (w.five a b c d)

instance (s : OmissionShape) (w : ShapeCheckData) : Decidable (shapeCheckPairs s w) := by
  unfold shapeCheckPairs
  infer_instance

def shapePairFromCheck (s : OmissionShape) (w : ShapeCheckData)
    (h : shapeCheckPairs s w) : ShapeCaseBoard s :=
  .pair fun a ah b bh ab => by
    rcases h a ah b bh ab with g|r
    · exact ⟨.direct ⟨w.pair a b,g⟩⟩
    · refine ⟨.withSix ?_⟩
      intro c ch
      rcases r c ch with d|p
      · exact Or.inl ⟨⟨w.six a b c,d⟩⟩
      · exact Or.inr (fun d dh => ⟨⟨w.five a b c d,p _ dh⟩⟩)

structure ShapeClosed where
  s : OmissionShape
  board : ShapeCaseBoard s

end UnionClosedBoundary.NineMask
