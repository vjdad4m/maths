import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset

def rankFourRootMask (i : Fin 15) : ℕ :=
  [60, 58, 54, 46, 30, 57, 53, 45, 29, 51, 43, 27, 39, 23, 15].getD i.val 0

def rankFourRoot (i : Fin 15) : Finset (Fin 6) := decodeSubset 6 (rankFourRootMask i)

def rankFourRootFamily (code : ℕ) : Finset (Finset (Fin 6)) :=
  (decodeSubset 15 code).image rankFourRoot

def rankFourOrbitCode (i : ℕ) : ℕ :=
  [255, 510, 639, 703, 751, 759, 763, 766, 927, 955, 957, 958, 1743, 1751, 1781, 1788, 1883, 1885, 1916, 2012, 5873, 5911, 5941, 5948].getD i 0

def rankFourPerm (p : ℕ) (i : Fin 6) : Fin 6 :=
  ⟨((p >>> (3*i.val)) &&& 7)%6, Nat.mod_lt _ (by decide)⟩

def RankFourCoverMatch (a c : ℕ) : Prop :=
  let k := c/262144
  let p := rankFourPerm (c%262144)
  k<24 ∧ (∀ i j : Fin 6,p i=p j→i=j) ∧
    (rankFourRootFamily (rankFourOrbitCode k)).image (fun A => A.image p)=rankFourRootFamily a

instance (a c : ℕ) : Decidable (RankFourCoverMatch a c) := by
  unfold RankFourCoverMatch
  infer_instance

theorem rankFourRoot_injective : Function.Injective rankFourRoot := by decide

theorem rankFourRoot_full :
    (univ:Finset (Fin 15)).image rankFourRoot=(univ:Finset (Fin 6)).powersetCard 4 := by decide

end UnionClosedBoundary
