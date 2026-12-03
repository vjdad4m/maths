import DagSixScores

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem score24 : ∀ j : Fin 32,cachedScore (chunkFive 24 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 24 j))) := by decide

theorem score25 : ∀ j : Fin 32,cachedScore (chunkFive 25 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 25 j))) := by decide

theorem score26 : ∀ j : Fin 32,cachedScore (chunkFive 26 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 26 j))) := by decide

theorem score27 : ∀ j : Fin 32,cachedScore (chunkFive 27 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 27 j))) := by decide

theorem score28 : ∀ j : Fin 32,cachedScore (chunkFive 28 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 28 j))) := by decide

theorem score29 : ∀ j : Fin 32,cachedScore (chunkFive 29 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 29 j))) := by decide

theorem score30 : ∀ j : Fin 32,cachedScore (chunkFive 30 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 30 j))) := by decide

theorem score31 : ∀ j : Fin 32,cachedScore (chunkFive 31 j)=
    score (DagFiveMemo.key (DagFive.graph (chunkFive 31 j))) := by decide


end DagSix
