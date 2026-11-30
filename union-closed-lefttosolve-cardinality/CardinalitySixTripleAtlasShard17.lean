import CardinalitySixTripleAtlasData

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

def sixTripleShard68Trace : SixTripleTrace :=
  .forceUnion 1 4 (.clash 5)

theorem sixTripleShard68 : UpperAtlasSound sixTripleRawAtlas 3900735518 65825 :=
  upperAtlas_from_check _ _ _ sixTripleShard68Trace (by decide +kernel)

def sixTripleShard69Trace : SixTripleTrace :=
  .forceUnion 2 4 (.clash 6)

theorem sixTripleShard69 : UpperAtlasSound sixTripleRawAtlas 3900735550 65857 :=
  upperAtlas_from_check _ _ _ sixTripleShard69Trace (by decide +kernel)

def sixTripleShard70Trace : SixTripleTrace :=
  .forceUnion 1 6 (.split 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0
  14 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 1 24
  (.forceUnion 2 24 (.badScore 1))))))))))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceScore 0 11 (.forbidScore 0 13
  (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 21 (.forceScore 0 24 (.badScore 2)))))))))) (.forceUnion 2
  17 (.forceUnion 4 17 (.split 18 (.forceScore 0 11 (.forbidScore 0 13 (.forbidScore 0 14 (.forbidScore 0 20
  (.forbidScore 0 22 (.forceScore 0 24 (.badScore 2))))))) (.forceUnion 4 18 (.forceScore 0 11 (.forbidScore 0 13
  (.badScore 2)))))))) (.forceUnion 1 12 (.forceUnion 2 12 (.badScore 0)))) (.forceUnion 1 10 (.forceUnion 4 10
  (.split 12 (.split 17 (.split 18 (.forbidScore 0 13 (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21
  (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1))))))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 10 18
  (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0 21 (.forceScore 0 24 (.forceUnion 1 24 (.badScore
  1)))))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.split 18 (.forbidScore 0 13 (.forbidScore 0 20 (.forbidScore 0
  22 (.forceScore 0 24 (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 1))))))) (.forceUnion 4 18 (.forceUnion 10 18
  (.forbidScore 0 13 (.badScore 2)))))))) (.forceUnion 1 12 (.forceScore 0 17 (.forceUnion 2 17 (.forceUnion 4 17
  (.badScore 0)))))))))

theorem sixTripleShard70 : UpperAtlasSound sixTripleRawAtlas 3900735614 66305 :=
  upperAtlas_from_check _ _ _ sixTripleShard70Trace (by decide +kernel)

def sixTripleShard71Trace : SixTripleTrace :=
  .forceUnion 1 6 (.forceUnion 2 9 (.forceUnion 4 9 (.split 10 (.split 12 (.split 17 (.split 18 (.forbidScore 0 14
  (.forceScore 0 19 (.forbidScore 0 20 (.forbidScore 0 21 (.forbidScore 0 22 (.forceScore 0 24 (.badScore 1)))))))
  (.forceUnion 1 18 (.forceUnion 4 18 (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 21 (.forceScore 0 24
  (.forceUnion 1 24 (.forceUnion 2 24 (.badScore 1)))))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.split 18 (.forbidScore 0 14 (.forbidScore 0 20 (.forbidScore 0 22 (.forceScore 0 24 (.forceUnion 2 24 (.badScore
  1)))))) (.forceUnion 4 18 (.forbidScore 0 14 (.badScore 2)))))))) (.forceUnion 2 12 (.forceScore 0 17 (.forceUnion
  2 17 (.forceUnion 4 17 (.badScore 0)))))) (.forceUnion 4 10 (.split 12 (.split 17 (.split 18 (.forceScore 0 19
  (.forbidScore 0 20 (.forbidScore 0 21 (.badScore 1)))) (.forceUnion 1 18 (.forceUnion 4 18 (.forceUnion 10 18
  (.forbidScore 0 20 (.forbidScore 0 21 (.badScore 1))))))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17
  (.split 18 (.forbidScore 0 20 (.forbidScore 0 22 (.badScore 1))) (.forceUnion 4 18 (.forceUnion 10 18
  (.forbidScore 0 20 (.forceScore 0 24 (.badScore 1)))))))))) (.split 17 (.forceScore 0 18 (.forceUnion 1 18
  (.forceUnion 4 18 (.badScore 0)))) (.forceUnion 2 17 (.forceUnion 4 17 (.forceUnion 9 17 (.forceScore 0 18
  (.forceUnion 4 18 (.badScore 0))))))))))))

theorem sixTripleShard71 : UpperAtlasSound sixTripleRawAtlas 3900736126 65793 :=
  upperAtlas_from_check _ _ _ sixTripleShard71Trace (by decide +kernel)

end UnionClosedBoundary.FiniteMask
