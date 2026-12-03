import PlanarBandGeometry

open scoped unitInterval
open SimpleGraph
namespace LapComplement

def PositiveBandSupport {V : Type*} (x band : V→ℕ) (a b : V) : Prop :=
  ∀ c : V, band c=band a →
    let d := lineDet (paraPoint (x a)) (paraPoint (x b)) (paraPoint (x c))
    0≤d ∧ (c≠a → c≠b → 0<d)

def NegativeBandSupport {V : Type*} (x band : V→ℕ) (a b : V) : Prop :=
  ∀ c : V, band c=band a →
    let d := lineDet (paraPoint (x a)) (paraPoint (x b)) (paraPoint (x c))
    d≤0 ∧ (c≠a → c≠b → d<0)

/-- Parabolic vertex coordinates, grouped in pairwise disjoint horizontal
intervals. Each edge supports all vertices in its own band. -/
structure CyclicBandLayout {V : Type*} (G : SimpleGraph V) where
  x : V→ℕ
  band : V→ℕ
  stride : ℕ
  injective : Function.Injective x
  lower : ∀ a, band a*stride≤x a
  upper : ∀ a, x a<(band a+1)*stride
  edgeBand : ∀ {a b}, G.Adj a b → band a=band b
  supports : ∀ {a b}, G.Adj a b → PositiveBandSupport x band a b ∨ NegativeBandSupport x band a b

variable {V : Type*} {G : SimpleGraph V} (L : CyclicBandLayout G)

def CyclicBandLayout.point (v : V) : Plane := paraPoint (L.x v)

theorem CyclicBandLayout.point_injective : Function.Injective L.point := by
  intro a b h
  have eq := congrArg Prod.fst h
  change (L.x a:ℝ)=(L.x b:ℝ) at eq
  apply L.injective
  exact_mod_cast eq

theorem CyclicBandLayout.point_in_band (a : V) :
    (L.band a*L.stride:ℕ)≤(L.point a).1 ∧ (L.point a).1<((L.band a+1)*L.stride:ℕ) := by
  change (L.band a*L.stride:ℕ)≤(L.x a:ℝ) ∧ (L.x a:ℝ)<((L.band a+1)*L.stride:ℕ)
  exact ⟨by exact_mod_cast L.lower a,by exact_mod_cast L.upper a⟩

theorem CyclicBandLayout.mix_in_band {a b : V} (edge : G.Adj a b) (t : I) :
    (L.band a*L.stride:ℕ)≤(planeMix (L.point a) (L.point b) t).1 ∧
      (planeMix (L.point a) (L.point b) t).1<((L.band a+1)*L.stride:ℕ) := by
  have P := L.point_in_band a
  have Q := L.point_in_band b
  rw [←L.edgeBand edge] at Q
  exact mix_in_half_open P.1 Q.1 P.2 Q.2 t.property.1 t.property.2

#print axioms CyclicBandLayout.mix_in_band
end LapComplement
