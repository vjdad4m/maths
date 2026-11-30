import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard48Trace : SixTripleTrace :=
  .forceUnion 1 4 (.clash 5)

theorem sixTripleShard48 : UpperAtlasSound sixTripleRawAtlas 3900735514 65829 :=
  upperAtlas_from_check _ _ _ sixTripleShard48Trace (by decide +kernel)

def sixTripleShard49Trace : SixTripleTrace :=
  .forceUnion 3 4 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 24
  (.badScore 1))))))))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceScore 0 11 (.forbidScore 0 13 (.badScore 2))))))
  (.forceUnion 3 17 (.forceUnion 4 17 (.forceScore 2 11 (.forceScore 2 13 (.forbidScore 0 14 (.badScore 2)))))))
  (.forceUnion 1 12 (.forceScore 0 11 (.forbidScore 0 14 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17
  (.badScore 0)))))))) (.forceUnion 1 10 (.forceUnion 4 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 13
  (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 1 18 (.forceUnion 4 18
  (.forceUnion 10 18 (.forbidScore 0 13 (.badScore 2)))))) (.forceUnion 3 17 (.forceUnion 4 17 (.split 18
  (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1))))) (.forceUnion 4 18
  (.badScore 2)))))) (.forceUnion 1 12 (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17 (.badScore 0)))))))))
  (.forceUnion 3 9 (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 14 (.forceScore 0 19
  (.forbidScore 0 20 (.forbidScore 0 21 (.badScore 1))))) (.forceUnion 1 18 (.forceUnion 4 18 (.forbidScore 0 14
  (.forbidScore 0 20 (.forbidScore 0 21 (.forceScore 0 24 (.badScore 1)))))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forceUnion 9 17 (.forceScore 2 14 (.forceScore 0 18 (.badScore 2))))))) (.split 17 (.forbidScore 0 14
  (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 4 18 (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forceUnion 9 17 (.forbidScore 0 14 (.forceScore 0 18 (.badScore 2)))))))) (.forceUnion 4 10 (.split 12 (.split
  17 (.forceScore 1 18 (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 10 18 (.badScore 1))))) (.forceUnion 3 17
  (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 1 18 (.forceUnion 4 18 (.badScore 2))))))) (.forceScore 1 19
  (.forceScore 1 21 (.forceScore 0 17 (.forceUnion 9 17 (.forceScore 0 18 (.forceUnion 4 18 (.badScore
  0)))))))))))))

theorem sixTripleShard49 : UpperAtlasSound sixTripleRawAtlas 3900735546 65861 :=
  upperAtlas_from_check _ _ _ sixTripleShard49Trace (by decide +kernel)

def sixTripleShard50Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 9 (.split 10 (.split 12 (.split 17 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14
  (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 4 18 (.badScore 0))))))) (.forceUnion 3 17 (.forceUnion 4 17
  (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))))) (.forceUnion 1 12 (.badScore 0)))
  (.forceUnion 1 10 (.forceUnion 4 10 (.split 12 (.split 17 (.forbidScore 0 13 (.forceScore 0 18 (.forceUnion 1 18
  (.forceUnion 4 18 (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forbidScore 0 13 (.forceScore 0 18
  (.forceUnion 4 18 (.badScore 0))))))) (.forceUnion 1 12 (.badScore 0)))))) (.forceUnion 3 9 (.forceUnion 4 9
  (.split 10 (.split 12 (.split 17 (.forbidScore 0 14 (.forceScore 0 18 (.forceUnion 1 18 (.forceUnion 4 18
  (.badScore 0))))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forbidScore 0 14 (.forceScore 0 18
  (.badScore 2))))))) (.forceUnion 6 12 (.badScore 0))) (.forceUnion 4 10 (.split 12 (.split 17 (.forceScore 0 18
  (.forceUnion 1 18 (.forceUnion 4 18 (.badScore 0)))) (.forceUnion 3 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))))))) (.forceScore 0 17 (.forceUnion 3 17 (.forceUnion 4 17
  (.badScore 0))))))))))

theorem sixTripleShard50 : UpperAtlasSound sixTripleRawAtlas 3900735610 65797 :=
  upperAtlas_from_check _ _ _ sixTripleShard50Trace (by decide +kernel)

def sixTripleShard51Trace : SixTripleTrace :=
  .forceUnion 1 4 (.forceUnion 1 16 (.forceUnion 4 16 (.forceUnion 1 20 (.split 3 (.split 6 (.split 9 (.split 10
  (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 12 (.badScore 2)))) (.forceUnion 1 10 (.forceUnion 4 10
  (.forceUnion 10 16 (.forceScore 2 7 (.forbidScore 0 12 (.badScore 2))))))) (.forceUnion 4 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 7 (.forceScore 0 11 (.forbidScore 0 12 (.badScore 2)))) (.forceUnion 1 10 (.forceUnion 4
  10 (.forceUnion 10 16 (.badScore 1)))))))) (.forceUnion 1 6 (.forceUnion 6 16 (.forceScore 0 9 (.forceUnion 4 9
  (.badScore 0)))))) (.forceUnion 3 4 (.forceUnion 3 16 (.split 6 (.split 9 (.split 10 (.forceScore 2 11
  (.forceScore 2 12 (.forceUnion 1 12 (.badScore 0)))) (.forceUnion 1 10 (.forceUnion 4 10 (.forceUnion 10 16
  (.forceScore 2 12 (.forceUnion 1 12 (.badScore 0))))))) (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16
  (.split 10 (.forceScore 2 12 (.forceUnion 12 16 (.badScore 0))) (.forceUnion 4 10 (.forceUnion 10 16 (.forbidScore
  1 12 (.badScore 2))))))))) (.forceUnion 6 16 (.split 9 (.forceScore 0 10 (.forceUnion 1 10 (.forceUnion 4 10
  (.badScore 0)))) (.forceUnion 3 9 (.forceUnion 4 9 (.forceUnion 9 16 (.forceScore 0 10 (.forceUnion 4 10
  (.badScore 0)))))))))))))))

theorem sixTripleShard51 : UpperAtlasSound sixTripleRawAtlas 3900801042 261 :=
  upperAtlas_from_check _ _ _ sixTripleShard51Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
