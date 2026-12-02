import ThirteenExclusions0
import ThirteenExclusions108
import ThirteenExclusions117
import ThirteenExclusions126
import ThirteenExclusions135
import ThirteenExclusions144
import ThirteenExclusions18
import ThirteenExclusions27
import ThirteenExclusions36
import ThirteenExclusions45
import ThirteenModels
import ThirteenExtra99
import ThirteenExtra107
import ThirteenExtra115
import ThirteenExtra123
import ThirteenExtra131
import ThirteenExtra139
import ThirteenExtra147
import ThirteenExtra155
import ThirteenBinding

/-! Case dispatch from the finite obstruction catalog to the eleven planar models. -/
namespace CubicAttachment.ThirteenPort.Normalize
open SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def catalogEntry (i : Fin 163) : Σ G : SimpleGraph V,DecidableRel G.Adj :=
  if h : i.val<9 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B0.model (⟨i.val-0,by omega⟩ : Fin 9)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<18 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B108.model (⟨i.val-9,by omega⟩ : Fin 9)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<27 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B117.model (⟨i.val-18,by omega⟩ : Fin 9)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<36 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B126.model (⟨i.val-27,by omega⟩ : Fin 9)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<45 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B135.model (⟨i.val-36,by omega⟩ : Fin 9)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<52 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B144.model (⟨i.val-45,by omega⟩ : Fin 7)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<61 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B18.model (⟨i.val-52,by omega⟩ : Fin 9)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<70 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B27.model (⟨i.val-61,by omega⟩ : Fin 9)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<79 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B36.model (⟨i.val-70,by omega⟩ : Fin 9)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<88 then
    let G := CubicAttachment.ThirteenPort.Exclusions.B45.model (⟨i.val-79,by omega⟩ : Fin 9)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<99 then
    let G := CubicAttachment.ThirteenPort.model (⟨i.val-88,by omega⟩ : Fin 11)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<107 then
    let G := CubicAttachment.ThirteenPort.Exclusions.N99.model (⟨i.val-99,by omega⟩ : Fin 8)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<115 then
    let G := CubicAttachment.ThirteenPort.Exclusions.N107.model (⟨i.val-107,by omega⟩ : Fin 8)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<123 then
    let G := CubicAttachment.ThirteenPort.Exclusions.N115.model (⟨i.val-115,by omega⟩ : Fin 8)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<131 then
    let G := CubicAttachment.ThirteenPort.Exclusions.N123.model (⟨i.val-123,by omega⟩ : Fin 8)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<139 then
    let G := CubicAttachment.ThirteenPort.Exclusions.N131.model (⟨i.val-131,by omega⟩ : Fin 8)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<147 then
    let G := CubicAttachment.ThirteenPort.Exclusions.N139.model (⟨i.val-139,by omega⟩ : Fin 8)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  if h : i.val<155 then
    let G := CubicAttachment.ThirteenPort.Exclusions.N147.model (⟨i.val-147,by omega⟩ : Fin 8)
    ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩ else
  let G := CubicAttachment.ThirteenPort.Exclusions.N155.model (⟨i.val-155,by omega⟩ : Fin 8)
  ⟨G,inferInstanceAs (DecidableRel G.Adj)⟩

def catalog (i : Fin 163) : SimpleGraph V := (catalogEntry i).1
instance (i : Fin 163) : DecidableRel (catalog i).Adj := (catalogEntry i).2

theorem catalog_positive (i : Fin 163) (P : PlanarTheorem.HasIndependentEdgeDrawing (catalog i)) :
    ∃ m : CubicAttachment.ThirteenPort.Model, Nonempty (catalog i ≃g CubicAttachment.ThirteenPort.model m) := by
  unfold catalog catalogEntry at P ⊢
  by_cases h0 : i.val<9
  · rw [dif_pos h0] at P ⊢
    exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B0.excluded _ P)
  · rw [dif_neg h0] at P ⊢
    by_cases h1 : i.val<18
    · rw [dif_pos h1] at P ⊢
      exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B108.excluded _ P)
    · rw [dif_neg h1] at P ⊢
      by_cases h2 : i.val<27
      · rw [dif_pos h2] at P ⊢
        exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B117.excluded _ P)
      · rw [dif_neg h2] at P ⊢
        by_cases h3 : i.val<36
        · rw [dif_pos h3] at P ⊢
          exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B126.excluded _ P)
        · rw [dif_neg h3] at P ⊢
          by_cases h4 : i.val<45
          · rw [dif_pos h4] at P ⊢
            exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B135.excluded _ P)
          · rw [dif_neg h4] at P ⊢
            by_cases h5 : i.val<52
            · rw [dif_pos h5] at P ⊢
              exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B144.excluded _ P)
            · rw [dif_neg h5] at P ⊢
              by_cases h6 : i.val<61
              · rw [dif_pos h6] at P ⊢
                exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B18.excluded _ P)
              · rw [dif_neg h6] at P ⊢
                by_cases h7 : i.val<70
                · rw [dif_pos h7] at P ⊢
                  exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B27.excluded _ P)
                · rw [dif_neg h7] at P ⊢
                  by_cases h8 : i.val<79
                  · rw [dif_pos h8] at P ⊢
                    exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B36.excluded _ P)
                  · rw [dif_neg h8] at P ⊢
                    by_cases h9 : i.val<88
                    · rw [dif_pos h9] at P ⊢
                      exact False.elim (CubicAttachment.ThirteenPort.Exclusions.B45.excluded _ P)
                    · rw [dif_neg h9] at P ⊢
                      by_cases h10 : i.val<99
                      · rw [dif_pos h10] at P ⊢
                        exact ⟨⟨i.val-88,by omega⟩,⟨RelIso.refl _⟩⟩
                      · rw [dif_neg h10] at P ⊢
                        by_cases h11 : i.val<107
                        · rw [dif_pos h11] at P ⊢
                          exact False.elim (CubicAttachment.ThirteenPort.Exclusions.N99.excluded _ P)
                        · rw [dif_neg h11] at P ⊢
                          by_cases h12 : i.val<115
                          · rw [dif_pos h12] at P ⊢
                            exact False.elim (CubicAttachment.ThirteenPort.Exclusions.N107.excluded _ P)
                          · rw [dif_neg h12] at P ⊢
                            by_cases h13 : i.val<123
                            · rw [dif_pos h13] at P ⊢
                              exact False.elim (CubicAttachment.ThirteenPort.Exclusions.N115.excluded _ P)
                            · rw [dif_neg h13] at P ⊢
                              by_cases h14 : i.val<131
                              · rw [dif_pos h14] at P ⊢
                                exact False.elim (CubicAttachment.ThirteenPort.Exclusions.N123.excluded _ P)
                              · rw [dif_neg h14] at P ⊢
                                by_cases h15 : i.val<139
                                · rw [dif_pos h15] at P ⊢
                                  exact False.elim (CubicAttachment.ThirteenPort.Exclusions.N131.excluded _ P)
                                · rw [dif_neg h15] at P ⊢
                                  by_cases h16 : i.val<147
                                  · rw [dif_pos h16] at P ⊢
                                    exact False.elim (CubicAttachment.ThirteenPort.Exclusions.N139.excluded _ P)
                                  · rw [dif_neg h16] at P ⊢
                                    by_cases h17 : i.val<155
                                    · rw [dif_pos h17] at P ⊢
                                      exact False.elim (CubicAttachment.ThirteenPort.Exclusions.N147.excluded _ P)
                                    · rw [dif_neg h17] at P ⊢
                                      exact False.elim (CubicAttachment.ThirteenPort.Exclusions.N155.excluded _ P)


def rowOK (c : Fin 3) (row : Binding × Fin 163) (o : Origin) : Prop :=
  match o with
  | .excluded f => row.1.Good c (catalog row.2) (.excluded f)
  | _ => True

instance (c : Fin 3) (row : Binding × Fin 163) (o : Origin) :
    Decidable (rowOK c row o) := by
  cases o <;> unfold rowOK <;> infer_instance

#print axioms catalog_positive
end CubicAttachment.ThirteenPort.Normalize
