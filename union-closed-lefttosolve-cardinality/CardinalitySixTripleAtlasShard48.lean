import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard192Trace : SixTripleTrace :=
  .forceUnion 1 2 (.clash 3)

theorem sixTripleShard192 : UpperAtlasSound sixTripleRawAtlas 3900735511 65800 :=
  upperAtlas_from_check _ _ _ sixTripleShard192Trace (by decide +kernel)

def sixTripleShard193Trace : SixTripleTrace :=
  .forceUnion 1 4 (.clash 5)

theorem sixTripleShard193 : UpperAtlasSound sixTripleRawAtlas 3900735519 65824 :=
  upperAtlas_from_check _ _ _ sixTripleShard193Trace (by decide +kernel)

def sixTripleShard194Trace : SixTripleTrace :=
  .forceUnion 2 4 (.clash 6)

theorem sixTripleShard194 : UpperAtlasSound sixTripleRawAtlas 3900735551 65856 :=
  upperAtlas_from_check _ _ _ sixTripleShard194Trace (by decide +kernel)

def sixTripleShard195Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0
  14 (.forceScore 0 19 (.forbidScore 0 21 (.forbidUnion 1 20 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 1 24
  (.forceUnion 2 24 (.forceUnion 4 24 (.badScore 0)))))))))))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceScore 0 11
  (.forbidScore 0 13 (.forbidScore 0 14 (.forbidScore 0 21 (.forbidUnion 1 20 (.forceScore 0 24 (.forceUnion 1 24
  (.badScore 2))))))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forbidScore 0 22 (.forbidUnion 2 20 (.forceScore 0 24 (.forceUnion 1 24 (.badScore 2))))))))
  (.forceUnion 4 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.badScore 2))))))))) (.forceUnion 1 12
  (.forceUnion 2 12 (.forceScore 0 11 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4 17 (.badScore 0))))))))
  (.forceUnion 1 10 (.forceUnion 4 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 13 (.forceScore 0 19
  (.forbidScore 0 21 (.forbidUnion 1 20 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 1 24 (.badScore 1))))))))
  (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 10 18 (.forbidScore 0 13 (.forbidScore 0 21 (.forbidUnion 1 20
  (.forceScore 0 24 (.forceUnion 1 24 (.forceUnion 4 24 (.badScore 0))))))))))) (.forceUnion 2 17 (.forceUnion 4 17
  (.split 18 (.forbidScore 0 13 (.forbidScore 0 22 (.forbidUnion 2 20 (.forceScore 0 24 (.forceUnion 1 24
  (.forceUnion 2 24 (.forceUnion 4 24 (.badScore 0)))))))) (.forceUnion 4 18 (.forceUnion 10 18 (.forbidScore 0 13
  (.forceScore 0 24 (.badScore 2))))))))) (.forceUnion 1 12 (.forceScore 0 19 (.forceScore 0 25 (.forceScore 0 26
  (.split 17 (.forceScore 0 18 (.forceUnion 4 18 (.badScore 0))) (.forceUnion 4 17 (.forceScore 0 18 (.forceUnion 4
  18 (.badScore 0)))))))))))))

theorem sixTripleShard195 : UpperAtlasSound sixTripleRawAtlas 3900735615 66304 :=
  upperAtlas_from_check _ _ _ sixTripleShard195Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
