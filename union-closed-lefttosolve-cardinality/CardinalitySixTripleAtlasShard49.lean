import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard196Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 2 9 (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 14
  (.forceScore 0 19 (.forbidScore 0 21 (.forbidUnion 1 20 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 1 24
  (.badScore 1)))))))) (.forceUnion 1 18 (.forceUnion 4 18 (.forbidScore 0 14 (.forbidScore 0 21 (.forbidUnion 1 20
  (.forceScore 0 24 (.forceUnion 1 24 (.forceUnion 2 24 (.forceUnion 4 24 (.badScore 0))))))))))) (.forceUnion 2 17
  (.forceUnion 4 17 (.forceUnion 9 17 (.split 18 (.forbidScore 0 14 (.forbidScore 0 22 (.forbidUnion 2 20
  (.forceScore 0 24 (.forceUnion 2 24 (.forceUnion 4 24 (.badScore 0))))))) (.forceUnion 4 18 (.forbidScore 0 14
  (.forceScore 0 24 (.badScore 2))))))))) (.forceUnion 2 12 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.split 17 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))) (.forceUnion 4 17 (.forceScore 0 18 (.forceUnion 4
  18 (.badScore 0)))))))))) (.forceUnion 4 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 19 (.forbidScore 0 21
  (.forbidUnion 1 20 (.forbidScore 0 22 (.badScore 1))))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 10 18
  (.forbidScore 0 21 (.forbidUnion 1 20 (.forceScore 0 24 (.badScore 1)))))))) (.forceUnion 2 17 (.forceUnion 4 17
  (.forceUnion 9 17 (.split 18 (.forbidScore 0 22 (.forbidUnion 2 20 (.forceScore 0 24 (.badScore 1)))) (.forceUnion
  4 18 (.forceUnion 10 18 (.forceScore 0 24 (.forceUnion 4 24 (.badScore 0)))))))))) (.split 17 (.forceScore 0 19
  (.forceScore 0 25 (.forceScore 0 26 (.forceScore 1 18 (.forceUnion 4 18 (.forbidScore 0 20 (.badScore 1)))))))
  (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 26 (.split 18 (.forbidScore 0 20 (.badScore
  1)) (.forceUnion 4 18 (.forbidScore 0 20 (.forceScore 0 24 (.badScore 1)))))))))))))))

theorem sixTripleShard196 : UpperAtlasSound sixTripleRawAtlas 3900736127 65792 :=
  upperAtlas_from_check _ _ _ sixTripleShard196Trace (by decide +kernel)

def sixTripleShard197Trace : SixTripleTrace :=
  .forceUnion 1 2 (.forceUnion 1 4 (.forceUnion 1 16 (.forceUnion 2 4 (.forceUnion 1 6 (.forceUnion 2 16
  (.forceUnion 1 18 (.forceUnion 4 16 (.forceUnion 1 20 (.forceUnion 2 20 (.split 9 (.split 10 (.forceScore 0 11
  (.forbidScore 0 13 (.badScore 2))) (.forceUnion 1 10 (.forceUnion 4 10 (.forceUnion 10 16 (.forbidScore 0 13
  (.badScore 2)))))) (.forceUnion 2 9 (.forceUnion 4 9 (.forceUnion 9 16 (.split 10 (.forbidScore 0 14 (.badScore
  2)) (.forceUnion 4 10 (.forceUnion 10 16 (.forceScore 0 24 (.forceUnion 4 24 (.badScore 0)))))))))))))))))))

theorem sixTripleShard197 : UpperAtlasSound sixTripleRawAtlas 3900801047 256 :=
  upperAtlas_from_check _ _ _ sixTripleShard197Trace (by decide +kernel)

def sixTripleShard198Trace : SixTripleTrace :=
  .forceUnion 1 2 (.forceUnion 1 4 (.forceUnion 1 8 (.forceUnion 2 4 (.forceUnion 1 6 (.forceUnion 2 8 (.forceUnion
  1 10 (.forceUnion 4 8 (.forceUnion 1 12 (.forceUnion 2 12 (.split 16 (.split 17 (.split 18 (.forceScore 0 19
  (.forbidScore 0 21 (.badScore 1))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 8 18 (.forbidScore 0 21
  (.badScore 1)))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 8 17 (.split 18 (.forbidScore 0 22 (.badScore
  1)) (.forceUnion 4 18 (.forceUnion 8 18 (.forceScore 0 24 (.forceUnion 4 24 (.badScore 0)))))))))) (.forceUnion 1
  16 (.forceUnion 2 16 (.forceUnion 1 18 (.forceUnion 4 16 (.forceUnion 1 20 (.forceUnion 2 20 (.forceUnion 8 16
  (.forceUnion 1 24 (.forceUnion 2 24 (.forceUnion 4 24 (.badScore 0)))))))))))))))))))))

theorem sixTripleShard198 : UpperAtlasSound sixTripleRawAtlas 3900735767 0 :=
  upperAtlas_from_check _ _ _ sixTripleShard198Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
